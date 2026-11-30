#pragma once
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef HF_MIN
#define HF_MIN(x, y) ((x) <= (y) ? (x) : (y))
#endif
#ifndef HF_MAX
#define HF_MAX(x, y) ((x) >= (y) ? (x) : (y))
#endif
#ifndef ARRAYSIZE
#define ARRAYSIZE(x) (sizeof(x) / sizeof(*(x)))
#endif
#ifndef HF_ATTR_UNUSED
#define HF_ATTR_UNUSED __attribute__((unused))
#endif
