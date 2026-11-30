// Minimal BSD sys/queue.h & POSIX type compatibility macros for Google Honggfuzz on Windows
#pragma once
#define TAILQ_HEAD(name, type) struct name { struct type *tqh_first; struct type **tqh_last; }
#define TAILQ_ENTRY(type) struct { struct type *tqe_next; struct type **tqe_prev; }
#define SIMPLEQ_HEAD(name, type) struct name { struct type *sqh_first; struct type **sqh_last; }
#define SIMPLEQ_ENTRY(type) struct { struct type *sqe_next; }
#ifdef _WIN32
typedef unsigned long long sigset_t;
typedef void *timer_t;
#endif
#ifndef LOG_E
#define LOG_E(...) ((void)0)
#endif

