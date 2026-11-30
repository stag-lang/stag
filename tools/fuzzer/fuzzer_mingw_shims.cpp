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

// MinGW-w64 / Clang COFF section brackets and optional sanitizer hooks for
// linking official LLVM libFuzzer (libclang_rt.fuzzer-x86_64.a) natively on Windows.
#include <cstddef>
#include <cstdint>

extern "C" {

// COFF alphabetical section brackets matching Clang's `.SCOV$CM` inline-8bit-counters section.
__attribute__((section(".SCOV$CA"), used)) uint8_t __start___sancov_cntrs[0] = {};
__attribute__((section(".SCOV$CZ"), used)) uint8_t __stop___sancov_cntrs[0] = {};

// Optional sanitizer hooks referenced by FuzzerExtFunctionsWindows.cpp when
// linking libFuzzer standalone on MinGW-w64 without ASan/MSan/LSan.
void __lsan_enable() {}
void __lsan_disable() {}
int __lsan_do_recoverable_leak_check() { return 0; }
int __sanitizer_acquire_crash_state() { return 1; }
int __sanitizer_install_malloc_and_free_hooks(void (*)(const volatile void *, size_t),
                                              void (*)(const volatile void *)) {
    return 0;
}
void __sanitizer_log_write(const char *, size_t) {}
void __sanitizer_purge_allocator() {}
void __sanitizer_print_memory_profile(size_t, size_t) {}
void __sanitizer_print_stack_trace() {}
void __sanitizer_symbolize_pc(void *, const char *, char *, size_t) {}
int __sanitizer_get_module_and_offset_for_pc(void *, char *, size_t, void **) { return 0; }
void __sanitizer_set_death_callback(void (*)(void)) {}
void __sanitizer_set_report_fd(void *) {}
void __msan_scoped_disable_interceptor_checks() {}
void __msan_scoped_enable_interceptor_checks() {}
void __msan_unpoison(const volatile void *, size_t) {}
void __msan_unpoison_param(size_t) {}
int __sanitizer_symbolize_global(void *, const char *, char *, size_t) { return 0; }
void __sanitizer_report_error_summary(const char *) {}

} // extern "C"
