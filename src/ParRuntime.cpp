// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Stag Language Contributors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

#include "stag/ParRuntime.hpp"

#include "stag/BuildCache.hpp"

#include <llvm/Support/Process.h>
#include <llvm/Support/Program.h>

#include <atomic>
#include <chrono>
#include <filesystem>
#include <fstream>
#include <functional>
#include <mutex>
#include <sstream>
#include <vector>

namespace stag {

namespace {

constexpr const char kParRuntimeCSource[] = R"STAG_PAR_RT(
/* Stag v0.1.0 Embedded Parallel Runtime
 * - Lock-free persistent spin-then-park thread pool (Win32 / POSIX)
 * - Strictly race-free per-worker sequence-slot dispatch (idle workers never touch g_pool.job!)
 * - Dekker-safe seq_cst wakeup protocol + race-free dynamic pool growth
 * - Static balanced chunking for uniform loops
 * - Wait-free guided dynamic self-scheduling (STAG_PAR_FLAG_GUIDED) for irregular/triangular/CSR loops
 * - 128-byte-aligned per-worker persistent reduction buffer (up to 16 simultaneous reductions, zero false sharing)
 * - Online per-(site, trip-bucket) empirical A/B autotuner (mode=3)
 */
#ifndef _WIN32
#if defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#define _DARWIN_C_SOURCE
#endif
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#endif

#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <stdatomic.h>

#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#else
#include <pthread.h>
#include <unistd.h>
#include <time.h>
#ifdef __APPLE__
#include <sys/sysctl.h>
#endif
#endif

#define STAG_PAR_MAX_THREADS 64
#define STAG_PAR_REDUCE_STRIDE 16
#define STAG_PAR_MAX_SITES 1024
#define STAG_PAR_NUM_BUCKETS 5
#define STAG_PAR_SPIN_ITERS 8000

#define STAG_PAR_FLAG_GUIDED 1

/* Worker ABI:
 *   chunk_start, chunk_end: half-open iteration indices [chunk_start, chunk_end)
 *   init_reduce: 1 on worker's first chunk (initialize reduction slots to monoid identity),
 *                0 on subsequent stolen chunks (load & accumulate into reduce_out!)
 *   env: captured outer local pointers
 *   reduce_out: 128-byte-aligned per-worker slot (16 x i64)
 */
typedef void (*stag_par_worker_fn)(int64_t chunk_start, int64_t chunk_end,
                                  int32_t init_reduce, void *env,
                                  int64_t *reduce_out);

typedef struct {
    int64_t start;
    uint64_t utrips;
    int32_t active_workers;
    int32_t num_reductions;
    int32_t flags;
    uint64_t min_grain;
    _Atomic uint64_t next_offset;
    stag_par_worker_fn worker;
    void *env;
    int64_t *reduce_buf;
} StagParJob;

/* Per-worker isolated dispatch slot (padded to 64 bytes to prevent false sharing).
 * Main thread increments slots[w].seq ONLY for w in [1, active_workers - 1].
 * Idle workers never wake, never touch g_pool.job, and never race across jobs! */
typedef struct {
    _Atomic uint64_t seq;
    int32_t expected_done;
    int32_t _pad[13];
} StagParWorkerSlot;

typedef struct {
    _Atomic int32_t completed;
    int32_t _pad_comp[15];
    _Atomic int32_t main_sleeping;
    int32_t _pad_msleep[15];
    _Atomic int32_t sleeping;
    _Atomic int32_t shutdown;
    int32_t hw_threads;
    int32_t pool_workers;
    int32_t stats_enabled;
    int32_t _pad_meta[11];
    uint64_t qpc_freq;
    StagParWorkerSlot slots[STAG_PAR_MAX_THREADS];
    StagParJob job;
#ifdef _WIN32
    SRWLOCK lock;
    CONDITION_VARIABLE cv_start;
    CONDITION_VARIABLE cv_done;
    HANDLE threads[STAG_PAR_MAX_THREADS];
#else
    pthread_mutex_t lock;
    pthread_cond_t cv_start;
    pthread_cond_t cv_done;
    pthread_t threads[STAG_PAR_MAX_THREADS];
#endif
} StagParPool;

typedef struct {
    int32_t state; /* 0=init, 1=probed_seq, 2=decided_seq, 3=decided_par */
    uint64_t seq_ns;
    uint64_t par_ns;
} StagTuneSlot;

static StagParPool g_pool;
static StagTuneSlot g_tune[STAG_PAR_MAX_SITES][STAG_PAR_NUM_BUCKETS];
static _Thread_local int g_in_par_worker = 0;

static inline void stag_cpu_pause(void) {
#ifdef _WIN32
    YieldProcessor();
#elif defined(__x86_64__) || defined(__i386__)
    __asm__ __volatile__("pause");
#elif defined(__aarch64__)
    __asm__ __volatile__("yield");
#endif
}

static uint64_t stag_now_ns(void) {
#ifdef _WIN32
    LARGE_INTEGER cnt;
    QueryPerformanceCounter(&cnt);
    uint64_t freq = g_pool.qpc_freq;
    if (freq == 0) {
        LARGE_INTEGER f;
        QueryPerformanceFrequency(&f);
        freq = (f.QuadPart > 0) ? (uint64_t)f.QuadPart : 10000000ULL;
    }
    uint64_t c = (uint64_t)cnt.QuadPart;
    uint64_t sec = c / freq;
    uint64_t rem = c % freq;
    return sec * 1000000000ULL + (rem * 1000000000ULL) / freq;
#else
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
#endif
}

static int32_t stag_detect_hw_threads(void) {
    const char *env = getenv("STAG_THREADS");
    if (env != NULL && env[0] != '\0') {
        int v = atoi(env);
        if (v >= 1 && v <= STAG_PAR_MAX_THREADS) {
            return (int32_t)v;
        }
    }
    int32_t n = 1;
#ifdef _WIN32
    SYSTEM_INFO si;
    GetSystemInfo(&si);
    n = (int32_t)si.dwNumberOfProcessors;
#elif defined(_SC_NPROCESSORS_ONLN)
    long c = sysconf(_SC_NPROCESSORS_ONLN);
    n = (c > 0) ? (int32_t)c : 1;
#elif defined(__APPLE__)
    int mib[2] = { CTL_HW, HW_NCPU };
    int cnt = 1;
    size_t sz = sizeof(cnt);
    if (sysctl(mib, 2, &cnt, &sz, NULL, 0) == 0 && cnt > 0) {
        n = (int32_t)cnt;
    }
#endif
    if (n < 1) n = 1;
    if (n > STAG_PAR_MAX_THREADS) n = STAG_PAR_MAX_THREADS;
    return n;
}

static inline int64_t stag_add_offset(int64_t base, uint64_t off) {
    return (int64_t)((uint64_t)base + off);
}

static void stag_run_worker(StagParJob *job, int32_t wid) {
    if (wid >= job->active_workers) return;
    int64_t *red_slot = (job->reduce_buf != NULL && job->num_reductions > 0)
                            ? (job->reduce_buf + (int64_t)wid * STAG_PAR_REDUCE_STRIDE)
                            : NULL;
    g_in_par_worker = 1;

    if ((job->flags & STAG_PAR_FLAG_GUIDED) != 0 &&
        job->utrips > (uint64_t)job->active_workers) {
        /* Wait-free guided dynamic self-scheduling:
         * Progressively shrinks chunks from remaining / (3 * W) down to min_grain
         * for near-linear scaling on triangular, prime, CSR, Mandelbrot & branch-skewed loops. */
        int32_t first_chunk = 1;
        const uint64_t utrips = job->utrips;
        const uint64_t divisor = (uint64_t)job->active_workers * 3ULL;
        const uint64_t min_grain = job->min_grain;

        for (;;) {
            uint64_t cur = atomic_load_explicit(&job->next_offset, memory_order_relaxed);
            if (cur >= utrips) break;
            uint64_t rem = utrips - cur;
            uint64_t chunk = rem / divisor;
            if (chunk < min_grain) chunk = min_grain;
            if (chunk > rem) chunk = rem;

            uint64_t lo = atomic_fetch_add_explicit(&job->next_offset, chunk, memory_order_relaxed);
            if (lo >= utrips) break;
            uint64_t hi = (utrips - lo > chunk) ? (lo + chunk) : utrips;

            job->worker(stag_add_offset(job->start, lo), stag_add_offset(job->start, hi),
                        first_chunk, job->env, red_slot);
            first_chunk = 0;
        }
        /* If another core finished all chunks before this worker claimed one,
         * still initialize red_slot to exact monoid identity so caller fold is unconditional. */
        if (first_chunk && red_slot != NULL) {
            job->worker(job->start, job->start, 1, job->env, red_slot);
        }
    } else {
        /* Static balanced contiguous chunking (optimal cache locality & hardware prefetcher). */
        uint64_t w64 = (uint64_t)wid;
        uint64_t nw = (uint64_t)job->active_workers;
        uint64_t base = job->utrips / nw;
        uint64_t rem = job->utrips % nw;
        uint64_t lo = w64 * base + (w64 < rem ? w64 : rem);
        uint64_t len = base + (w64 < rem ? 1ULL : 0ULL);
        uint64_t hi = lo + len;
        job->worker(stag_add_offset(job->start, lo), stag_add_offset(job->start, hi),
                    1, job->env, red_slot);
    }

    g_in_par_worker = 0;
}

#ifdef _WIN32
static DWORD WINAPI stag_worker_main(LPVOID arg)
#else
static void *stag_worker_main(void *arg)
#endif
{
    const int32_t wid = (int32_t)(intptr_t)arg;
    StagParWorkerSlot *slot = &g_pool.slots[wid];
    uint64_t my_seq = 0;

    for (;;) {
        uint64_t cur_seq = atomic_load_explicit(&slot->seq, memory_order_acquire);
        if (cur_seq == my_seq) {
            int spin = 0;
            while (spin < STAG_PAR_SPIN_ITERS) {
                cur_seq = atomic_load_explicit(&slot->seq, memory_order_acquire);
                if (cur_seq != my_seq || atomic_load_explicit(&g_pool.shutdown, memory_order_relaxed)) {
                    break;
                }
                stag_cpu_pause();
                ++spin;
            }
        }
        if (cur_seq == my_seq) {
#ifdef _WIN32
            AcquireSRWLockExclusive(&g_pool.lock);
            atomic_fetch_add_explicit(&g_pool.sleeping, 1, memory_order_seq_cst);
            while ((cur_seq = atomic_load_explicit(&slot->seq, memory_order_seq_cst)) == my_seq &&
                   !atomic_load_explicit(&g_pool.shutdown, memory_order_relaxed)) {
                SleepConditionVariableSRW(&g_pool.cv_start, &g_pool.lock, INFINITE, 0);
            }
            atomic_fetch_sub_explicit(&g_pool.sleeping, 1, memory_order_relaxed);
            ReleaseSRWLockExclusive(&g_pool.lock);
#else
            pthread_mutex_lock(&g_pool.lock);
            atomic_fetch_add_explicit(&g_pool.sleeping, 1, memory_order_seq_cst);
            while ((cur_seq = atomic_load_explicit(&slot->seq, memory_order_seq_cst)) == my_seq &&
                   !atomic_load_explicit(&g_pool.shutdown, memory_order_relaxed)) {
                pthread_cond_wait(&g_pool.cv_start, &g_pool.lock);
            }
            atomic_fetch_sub_explicit(&g_pool.sleeping, 1, memory_order_relaxed);
            pthread_mutex_unlock(&g_pool.lock);
#endif
        }
        if (atomic_load_explicit(&g_pool.shutdown, memory_order_acquire)) {
            break;
        }
        my_seq = cur_seq;
        /* Capture expected_done BEFORE signaling completed so we never touch shared job state after fetch_add! */
        const int32_t expected_done = slot->expected_done;
        stag_run_worker(&g_pool.job, wid);
        const int32_t done = atomic_fetch_add_explicit(&g_pool.completed, 1, memory_order_seq_cst) + 1;
        if (done == expected_done &&
            atomic_load_explicit(&g_pool.main_sleeping, memory_order_seq_cst) != 0) {
#ifdef _WIN32
            AcquireSRWLockExclusive(&g_pool.lock);
            WakeConditionVariable(&g_pool.cv_done);
            ReleaseSRWLockExclusive(&g_pool.lock);
#else
            pthread_mutex_lock(&g_pool.lock);
            pthread_cond_signal(&g_pool.cv_done);
            pthread_mutex_unlock(&g_pool.lock);
#endif
        }
    }
#ifdef _WIN32
    return 0;
#else
    return NULL;
#endif
}

static void stag_pool_init_impl(void) {
    atomic_store(&g_pool.completed, 0);
    atomic_store(&g_pool.main_sleeping, 0);
    atomic_store(&g_pool.sleeping, 0);
    atomic_store(&g_pool.shutdown, 0);
    for (int32_t w = 0; w < STAG_PAR_MAX_THREADS; ++w) {
        atomic_store(&g_pool.slots[w].seq, 0);
        g_pool.slots[w].expected_done = 0;
    }
#ifdef _WIN32
    LARGE_INTEGER f;
    QueryPerformanceFrequency(&f);
    g_pool.qpc_freq = (f.QuadPart > 0) ? (uint64_t)f.QuadPart : 10000000ULL;
#else
    g_pool.qpc_freq = 1000000000ULL;
#endif
    g_pool.hw_threads = stag_detect_hw_threads();
    g_pool.pool_workers = g_pool.hw_threads - 1;
    const char *st = getenv("STAG_PAR_STATS");
    g_pool.stats_enabled = (st != NULL && st[0] == '1') ? 1 : 0;
#ifdef _WIN32
    InitializeSRWLock(&g_pool.lock);
    InitializeConditionVariable(&g_pool.cv_start);
    InitializeConditionVariable(&g_pool.cv_done);
    for (int32_t w = 1; w <= g_pool.pool_workers; ++w) {
        g_pool.threads[w] = CreateThread(NULL, 0, stag_worker_main, (LPVOID)(intptr_t)w, 0, NULL);
    }
#else
    pthread_mutex_init(&g_pool.lock, NULL);
    pthread_cond_init(&g_pool.cv_start, NULL);
    pthread_cond_init(&g_pool.cv_done, NULL);
    for (int32_t w = 1; w <= g_pool.pool_workers; ++w) {
        pthread_create(&g_pool.threads[w], NULL, stag_worker_main, (void *)(intptr_t)w);
    }
#endif
}

#ifdef _WIN32
static INIT_ONCE g_pool_once = INIT_ONCE_STATIC_INIT;
static BOOL CALLBACK stag_pool_once_cb(PINIT_ONCE o, PVOID p, PVOID *ctx) {
    (void)o; (void)p; (void)ctx;
    stag_pool_init_impl();
    return TRUE;
}
static void stag_ensure_pool(void) {
    InitOnceExecuteOnce(&g_pool_once, stag_pool_once_cb, NULL, NULL);
}
#else
static pthread_once_t g_pool_once = PTHREAD_ONCE_INIT;
static void stag_ensure_pool(void) {
    pthread_once(&g_pool_once, stag_pool_init_impl);
}
#endif

static void stag_grow_pool_if_needed(int32_t needed_workers) {
    if (needed_workers <= g_pool.pool_workers) return;
    if (needed_workers >= STAG_PAR_MAX_THREADS) needed_workers = STAG_PAR_MAX_THREADS - 1;
#ifdef _WIN32
    AcquireSRWLockExclusive(&g_pool.lock);
    for (int32_t w = g_pool.pool_workers + 1; w <= needed_workers; ++w) {
        atomic_store_explicit(&g_pool.slots[w].seq, 0, memory_order_relaxed);
        g_pool.slots[w].expected_done = 0;
        g_pool.threads[w] = CreateThread(NULL, 0, stag_worker_main, (LPVOID)(intptr_t)w, 0, NULL);
    }
    g_pool.pool_workers = needed_workers;
    ReleaseSRWLockExclusive(&g_pool.lock);
#else
    pthread_mutex_lock(&g_pool.lock);
    for (int32_t w = g_pool.pool_workers + 1; w <= needed_workers; ++w) {
        atomic_store_explicit(&g_pool.slots[w].seq, 0, memory_order_relaxed);
        g_pool.slots[w].expected_done = 0;
        pthread_create(&g_pool.threads[w], NULL, stag_worker_main, (void *)(intptr_t)w);
    }
    g_pool.pool_workers = needed_workers;
    pthread_mutex_unlock(&g_pool.lock);
#endif
}

static int32_t stag_dispatch_parallel(int64_t start, uint64_t utrips, int32_t active_workers,
                                     int32_t flags, stag_par_worker_fn worker, void *env,
                                     int64_t *reduce_buf, int32_t num_reductions) {
    stag_grow_pool_if_needed(active_workers - 1);

    uint64_t mg = utrips / ((uint64_t)active_workers * 64ULL);
    if (mg < 1ULL) mg = 1ULL;
    if (mg > 64ULL) mg = 64ULL;

    g_pool.job.start = start;
    g_pool.job.utrips = utrips;
    g_pool.job.active_workers = active_workers;
    g_pool.job.num_reductions = num_reductions;
    g_pool.job.flags = flags;
    g_pool.job.min_grain = mg;
    atomic_store_explicit(&g_pool.job.next_offset, 0, memory_order_relaxed);
    g_pool.job.worker = worker;
    g_pool.job.env = env;
    g_pool.job.reduce_buf = reduce_buf;
    atomic_store_explicit(&g_pool.completed, 0, memory_order_relaxed);

    const int32_t expected = active_workers - 1;
    /* Publish strictly to active workers 1..expected with seq_cst barrier against Dekker lost-wakeup */
    for (int32_t w = 1; w <= expected; ++w) {
        g_pool.slots[w].expected_done = expected;
        atomic_fetch_add_explicit(&g_pool.slots[w].seq, 1, memory_order_seq_cst);
    }
    if (atomic_load_explicit(&g_pool.sleeping, memory_order_seq_cst) > 0) {
#ifdef _WIN32
        AcquireSRWLockExclusive(&g_pool.lock);
        WakeAllConditionVariable(&g_pool.cv_start);
        ReleaseSRWLockExclusive(&g_pool.lock);
#else
        pthread_mutex_lock(&g_pool.lock);
        pthread_cond_broadcast(&g_pool.cv_start);
        pthread_mutex_unlock(&g_pool.lock);
#endif
    }

    /* Main thread executes worker 0 immediately */
    stag_run_worker(&g_pool.job, 0);

    /* Wait for helper workers 1..expected (zero-lock Dekker spin-then-park) */
    int spin = 0;
    while (atomic_load_explicit(&g_pool.completed, memory_order_acquire) < expected) {
        if (spin < STAG_PAR_SPIN_ITERS) {
            stag_cpu_pause();
            ++spin;
        } else {
#ifdef _WIN32
            AcquireSRWLockExclusive(&g_pool.lock);
            atomic_store_explicit(&g_pool.main_sleeping, 1, memory_order_seq_cst);
            while (atomic_load_explicit(&g_pool.completed, memory_order_seq_cst) < expected) {
                SleepConditionVariableSRW(&g_pool.cv_done, &g_pool.lock, INFINITE, 0);
            }
            atomic_store_explicit(&g_pool.main_sleeping, 0, memory_order_relaxed);
            ReleaseSRWLockExclusive(&g_pool.lock);
#else
            pthread_mutex_lock(&g_pool.lock);
            atomic_store_explicit(&g_pool.main_sleeping, 1, memory_order_seq_cst);
            while (atomic_load_explicit(&g_pool.completed, memory_order_seq_cst) < expected) {
                pthread_cond_wait(&g_pool.cv_done, &g_pool.lock);
            }
            atomic_store_explicit(&g_pool.main_sleeping, 0, memory_order_relaxed);
            pthread_mutex_unlock(&g_pool.lock);
#endif
        }
    }
    return active_workers;
}

static inline int32_t stag_run_seq(int64_t start, int64_t end, stag_par_worker_fn worker,
                                  void *env, int64_t *reduce_buf) {
    worker(start, end, 1, env, reduce_buf);
    return 1;
}

static inline int32_t stag_size_bucket(uint64_t utrips) {
    if (utrips < 64ULL) return 0;
    if (utrips < 512ULL) return 1;
    if (utrips < 4096ULL) return 2;
    if (utrips < 65536ULL) return 3;
    return 4;
}

/* mode: 1=auto, 2=force, 3=autotune; flags: bit0=STAG_PAR_FLAG_GUIDED */
int32_t __stag_par_for(int64_t start, int64_t end, int64_t min_trips, int32_t mode,
                      int32_t loop_site_id, int32_t requested_threads, int32_t flags,
                      stag_par_worker_fn worker, void *env,
                      int64_t *reduce_buf, int32_t num_reductions) {
    if (end <= start) return 0;
    uint64_t utrips = (uint64_t)end - (uint64_t)start;

    /* Never nest parallel regions; run inner calls sequentially with zero deadlock risk. */
    if (g_in_par_worker || utrips < 2ULL || requested_threads == 1) {
        return stag_run_seq(start, end, worker, env, reduce_buf);
    }

    stag_ensure_pool();

    int32_t max_t = (requested_threads > 0) ? requested_threads : g_pool.hw_threads;
    if (max_t > STAG_PAR_MAX_THREADS) max_t = STAG_PAR_MAX_THREADS;
    if (max_t <= 1) {
        return stag_run_seq(start, end, worker, env, reduce_buf);
    }

    int32_t active = (utrips < (uint64_t)max_t) ? (int32_t)utrips : max_t;
    uint64_t umin = (min_trips > 2) ? (uint64_t)min_trips : 2ULL;

    if (mode == 1) { /* auto */
        if (utrips < umin) {
            return stag_run_seq(start, end, worker, env, reduce_buf);
        }
        /* Smooth worker scaling: don't wake 16 threads for a loop barely above min_trips */
        if (requested_threads <= 0) {
            uint64_t grain = (umin > 4ULL) ? (umin / 2ULL) : 1ULL;
            uint64_t ideal = utrips / grain;
            if (ideal < 2ULL) ideal = 2ULL;
            if (ideal < (uint64_t)active) active = (int32_t)ideal;
        }
        return stag_dispatch_parallel(start, utrips, active, flags, worker, env, reduce_buf,
                                     num_reductions);
    }

    if (mode == 2) { /* force */
        return stag_dispatch_parallel(start, utrips, active, flags, worker, env, reduce_buf,
                                     num_reductions);
    }

    if (mode == 3) { /* autotune: empirical per-(site, bucket) A/B measurement */
        int32_t site = (loop_site_id >= 0) ? (loop_site_id % STAG_PAR_MAX_SITES) : 0;
        int32_t bkt = stag_size_bucket(utrips);
        StagTuneSlot *slot = &g_tune[site][bkt];

        if (slot->state == 2) {
            return stag_run_seq(start, end, worker, env, reduce_buf);
        }
        if (slot->state == 3) {
            return stag_dispatch_parallel(start, utrips, active, flags, worker, env, reduce_buf,
                                         num_reductions);
        }
        if (slot->state == 0) {
            /* If this is a huge single-shot loop far above calibrated min_trips, run parallel directly */
            if (utrips >= umin * 4ULL) {
                uint64_t t0 = stag_now_ns();
                int32_t w = stag_dispatch_parallel(start, utrips, active, flags, worker, env,
                                                  reduce_buf, num_reductions);
                uint64_t t1 = stag_now_ns();
                slot->par_ns = (t1 > t0) ? (t1 - t0) : 1ULL;
                slot->state = 3;
                if (g_pool.stats_enabled) {
                    fprintf(stderr,
                            "[stag-par autotune] site #%d bucket %d (trips=%llu, %s): large-loop PAR (%lluus)\n",
                            site, bkt, (unsigned long long)utrips,
                            (flags & STAG_PAR_FLAG_GUIDED) ? "guided" : "static",
                            (unsigned long long)(slot->par_ns / 1000ULL));
                }
                return w;
            }
            uint64_t t0 = stag_now_ns();
            int32_t w = stag_run_seq(start, end, worker, env, reduce_buf);
            uint64_t t1 = stag_now_ns();
            slot->seq_ns = (t1 > t0) ? (t1 - t0) : 1ULL;
            slot->state = 1;
            return w;
        }
        /* state == 1: probe parallel and compare empirically against seq_ns */
        uint64_t t0 = stag_now_ns();
        int32_t w = stag_dispatch_parallel(start, utrips, active, flags, worker, env, reduce_buf,
                                          num_reductions);
        uint64_t t1 = stag_now_ns();
        slot->par_ns = (t1 > t0) ? (t1 - t0) : 1ULL;
        /* Commit to PAR only if empirically at least 8% faster than sequential */
        if (slot->par_ns * 100ULL < slot->seq_ns * 92ULL) {
            slot->state = 3;
        } else {
            slot->state = 2;
        }
        if (g_pool.stats_enabled) {
            fprintf(stderr,
                    "[stag-par autotune] site #%d bucket %d (trips=%llu, %s): seq=%lluus par=%lluus -> %s\n",
                    site, bkt, (unsigned long long)utrips,
                    (flags & STAG_PAR_FLAG_GUIDED) ? "guided" : "static",
                    (unsigned long long)(slot->seq_ns / 1000ULL),
                    (unsigned long long)(slot->par_ns / 1000ULL),
                    slot->state == 3 ? "PAR" : "SEQ");
        }
        return w;
    }

    return stag_run_seq(start, end, worker, env, reduce_buf);
}
)STAG_PAR_RT";

} // namespace

std::string_view getEmbeddedParRuntimeSource() noexcept {
    return std::string_view(kParRuntimeCSource);
}

std::optional<std::string> ensureParRuntimeObject(const std::string &targetTriple,
                                                  DiagnosticEngine &diags) {
    namespace fs = std::filesystem;
    static std::mutex cacheMtx;
    std::lock_guard<std::mutex> lk(cacheMtx);

    const std::string key = "v002_" + (targetTriple.empty() ? std::string("host") : targetTriple);
    const size_t h = std::hash<std::string>{}(key);
    std::ostringstream tag;
    tag << "stag_par_rt_v002_" << std::hex << h;

    const fs::path cacheDir = fs::temp_directory_path() / "stag_par_rt_cache";
    std::error_code ec;
    fs::create_directories(cacheDir, ec);
    const fs::path objPath = cacheDir / (tag.str() + ".o");

    if (fs::exists(objPath, ec) && fs::file_size(objPath, ec) > 0) {
        return objPath.string();
    }

    // Use a per-process unique staging path for .c and .o so concurrent `stagc --par`
    // processes never race on truncating or overwriting the shared cache file on Windows/POSIX.
    static std::atomic<uint64_t> gStageSeq{0};
    const uint64_t pid = static_cast<uint64_t>(llvm::sys::Process::getProcessId());
    const uint64_t ts = static_cast<uint64_t>(
        std::chrono::steady_clock::now().time_since_epoch().count());
    const uint64_t seq = gStageSeq.fetch_add(1, std::memory_order_relaxed);
    const std::string uniq =
        tag.str() + "." + std::to_string(pid) + "." + std::to_string(ts) + "." + std::to_string(seq);
    const fs::path tmpSrcPath = cacheDir / (uniq + ".c");
    const fs::path tmpObjPath = cacheDir / (uniq + ".o");

    {
        std::ofstream ofs(tmpSrcPath, std::ios::binary | std::ios::trunc);
        if (!ofs) {
            diags.error("E8012", "failed writing embedded parallel runtime source", Span{});
            return std::nullopt;
        }
        ofs << kParRuntimeCSource;
    }

    auto clangPath = llvm::sys::findProgramByName("clang");
    if (!clangPath) {
        clangPath = llvm::sys::findProgramByName("gcc");
    }
    if (!clangPath) {
        fs::remove(tmpSrcPath, ec);
        diags.error("E8012", "could not locate 'clang' or 'gcc' to compile parallel runtime",
                    Span{});
        return std::nullopt;
    }

    const std::string srcStr = tmpSrcPath.string();
    const std::string tmpObjStr = tmpObjPath.string();
    const std::string targetFlag = targetTriple.empty() ? "" : ("--target=" + targetTriple);
    std::vector<llvm::StringRef> args;
    args.push_back(*clangPath);
    if (!targetFlag.empty()) args.push_back(targetFlag);
    args.push_back("-O2");
    args.push_back("-std=c11");
#ifndef _WIN32
    if (targetTriple.empty() || targetTriple.find("windows") == std::string::npos) {
        args.push_back("-fPIC");
    }
#endif
    args.push_back("-c");
    args.push_back(srcStr);
    args.push_back("-o");
    args.push_back(tmpObjStr);

    std::string execErr;
    const int rc = llvm::sys::ExecuteAndWait(*clangPath, args, std::nullopt, {}, 0, 0, &execErr);
    fs::remove(tmpSrcPath, ec);
    if (rc != 0) {
        fs::remove(tmpObjPath, ec);
        diags.error("E8012",
                    "failed compiling embedded parallel runtime (exit=" + std::to_string(rc) +
                        (execErr.empty() ? "" : (": " + execErr)) + ")",
                    Span{});
        return std::nullopt;
    }

    if (!publishTempFileAtomic(tmpObjPath, objPath)) {
        // Another concurrent process may have published objPath at the same instant.
        fs::remove(tmpObjPath, ec);
        if (!fs::exists(objPath, ec) || fs::file_size(objPath, ec) == 0) {
            diags.error("E8012", "failed publishing embedded parallel runtime object", Span{});
            return std::nullopt;
        }
    }

    return objPath.string();
}

} // namespace stag
