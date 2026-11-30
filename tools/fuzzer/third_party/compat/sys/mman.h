// Minimal Windows compatibility stub for Gramatron's gramfuzz-util.c.
#pragma once
#define PROT_READ 1
#define MAP_PRIVATE 2
#define MAP_FAILED ((void *)-1)
static inline void *mmap(void *a, size_t b, int c, int d, int e, long f) {
    (void)a; (void)b; (void)c; (void)d; (void)e; (void)f;
    return MAP_FAILED;
}
static inline int munmap(void *a, size_t b) { (void)a; (void)b; return 0; }
