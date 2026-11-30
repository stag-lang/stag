// Minimal cross-platform AFL++ state & helper header for embedding official
// AFL++ (`afl-mutations.h`) and Google Honggfuzz (`mangle.c`) natively on Windows/Linux.
#pragma once

#include <ctype.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint8_t  u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;
typedef int8_t   s8;
typedef int16_t  s16;
typedef int32_t  s32;
typedef int64_t  s64;

#ifndef MAX_FILE
#define MAX_FILE (1024 * 1024)
#endif

#ifndef ARITH_MAX
#define ARITH_MAX 35
#endif

#ifndef HAVOC_BLK_SMALL
#define HAVOC_BLK_SMALL 32
#define HAVOC_BLK_MEDIUM 128
#define HAVOC_BLK_LARGE 1500
#define HAVOC_BLK_XL 32768
#endif

#ifndef INTERESTING_8
#define INTERESTING_8 \
  -128, -1, 0, 1, 16, 32, 64, 100, 127
#endif
#ifndef INTERESTING_16
#define INTERESTING_16 \
  -32768, -129, 128, 255, 256, 512, 1000, 1024, 4096, 32767
#endif
#ifndef INTERESTING_32
#define INTERESTING_32 \
  -2147483648LL, -100663046, -32769, 32768, 65535, 65536, 100663045, 2147483647
#endif

#ifndef MIN
#define MIN(a, b) ((a) < (b) ? (a) : (b))
#endif
#ifndef MAX
#define MAX(a, b) ((a) > (b) ? (a) : (b))
#endif

#ifndef likely
#define likely(_x) __builtin_expect(!!(_x), 1)
#endif
#ifndef unlikely
#define unlikely(_x) __builtin_expect(!!(_x), 0)
#endif

#ifndef SWAP16
#define SWAP16(_x) __builtin_bswap16((u16)(_x))
#endif
#ifndef SWAP32
#define SWAP32(_x) __builtin_bswap32((u32)(_x))
#endif
#ifndef SWAP64
#define SWAP64(_x) __builtin_bswap64((u64)(_x))
#endif

static inline u16 afl_extract16(const u8 *buf, u32 pos) {
    u16 v;
    memcpy(&v, buf + pos, 2);
    return v;
}
static inline u32 afl_extract32(const u8 *buf, u32 pos) {
    u32 v;
    memcpy(&v, buf + pos, 4);
    return v;
}
static inline void afl_insert16(u8 *buf, u32 pos, u16 v) {
    memcpy(buf + pos, &v, 2);
}
static inline void afl_insert32(u8 *buf, u32 pos, u32 v) {
    memcpy(buf + pos, &v, 4);
}
#define EXTRACT16(buf, pos) afl_extract16((buf), (pos))
#define EXTRACT32(buf, pos) afl_extract32((buf), (pos))
#define INSERT16(buf, pos, val) afl_insert16((buf), (pos), (u16)(val))
#define INSERT32(buf, pos, val) afl_insert32((buf), (pos), (u32)(val))

#ifndef MOPT_OP_MAX
#define MOPT_OP_MAX 32
#define MOPT_LUT_SIZE 128
#define MOPT_NUM_CTX 6
#define MOPT_FIND_SCALE 1024
#define MOPT_DECAY_NUM 7
#define MOPT_DECAY_DEN 8
#define MOPT_PRIOR_NUM 3
#define MOPT_PRIOR_DEN 4
#define MOPT_PRIOR_MIN_NUM 1
#define MOPT_PRIOR_ANNEAL 8
#define MOPT_ARM_MIN_SAMPLES 64
#define MOPT_ARM_DECAY_NUM 7
#define MOPT_ARM_DECAY_DEN 8
#endif

struct mopt_ctx {
    u64 op_uses[MOPT_OP_MAX];
    u64 op_finds[MOPT_OP_MAX];
    u32 learned_array[MOPT_LUT_SIZE];
    u64 last_rebuild_execs;
    u32 rebuild_count;
    u8 active_arm;
    u64 arm_finds[2];
    u64 arm_time_us[2];
    u64 arm_execs[2];
};

struct mopt_adaptive {
    u8 enabled;
    u32 cur_ctx;
    u32 round_cnt;
    u8 round_list[256];
    struct mopt_ctx ctx[MOPT_NUM_CTX];
};

struct extra_data {
    u8 *data;
    u32 len;
    u32 hit_cnt;
};

typedef struct afl_state {
    struct extra_data *extras;
    u32 extras_cnt;
    struct extra_data *a_extras;
    u32 a_extras_cnt;
    u32 queue_cycle;
    u32 run_over10m;
    u64 rand_s[2];
    struct mopt_adaptive mopt_adaptive;
} afl_state_t;

#ifdef __cplusplus
extern "C" {
#endif
u32 mopt_ctx_index(u8 input_mode, u8 fuzz_mode);
void mopt_adaptive_init(afl_state_t *afl);
void mopt_round_reset(afl_state_t *afl);
void mopt_record_use(afl_state_t *afl, u32 op);
void mopt_commit_round(afl_state_t *afl, u8 found);
void mopt_rebuild_ctx(struct mopt_ctx *c, const u32 *prior, u32 prior_len);
void mopt_policy_update(struct mopt_ctx *c);
const u32 *mopt_choose_array(afl_state_t *afl, u32 ctx_idx,
                             const u32 *static_arr, u32 static_len,
                             u32 *out_len);
void mopt_stage_account(afl_state_t *afl, u32 ctx_idx, u64 finds, u64 time_us,
                        u64 execs);
#ifdef __cplusplus
}
#endif

static inline u64 afl_xorshift128plus(afl_state_t *afl) {
    u64 s1 = afl->rand_s[0];
    const u64 s0 = afl->rand_s[1];
    afl->rand_s[0] = s0;
    s1 ^= s1 << 23;
    afl->rand_s[1] = s1 ^ s0 ^ (s1 >> 18) ^ (s0 >> 5);
    return afl->rand_s[1] + s0;
}

static inline void rand_set_seed(afl_state_t *afl, u64 seed) {
    afl->rand_s[0] = seed ^ 0x9e3779b97f4a7c15ULL;
    afl->rand_s[1] = (seed * 6364136223846793005ULL + 1442695040888963407ULL) | 1ULL;
}

static inline u32 rand_below(afl_state_t *afl, u32 limit) {
    if (limit <= 1) return 0;
    return (u32)(afl_xorshift128plus(afl) % (u64)limit);
}

static inline u32 rand_next(afl_state_t *afl) {
    return (u32)afl_xorshift128plus(afl);
}

#ifndef PFATAL
#define PFATAL(...) do { abort(); } while (0)
#endif
#ifndef FATAL
#define FATAL(...) do { abort(); } while (0)
#endif
#ifndef WARNF
#define WARNF(...) do {} while (0)
#endif
