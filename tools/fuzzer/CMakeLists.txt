# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Stag Language Contributors
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

cmake_minimum_required(VERSION 3.20)
get_filename_component(STAG_ROOT "${CMAKE_CURRENT_SOURCE_DIR}/../.." ABSOLUTE)
if(NOT DEFINED STAG_VERSION OR "${STAG_VERSION}" STREQUAL "")
    file(STRINGS "${STAG_ROOT}/VERSION" _stag_ver_lines LIMIT_COUNT 1)
    list(GET _stag_ver_lines 0 STAG_VERSION)
endif()
string(STRIP "${STAG_VERSION}" STAG_VERSION)
string(REGEX REPLACE "-.*$" "" STAG_CMAKE_VERSION "${STAG_VERSION}")
project(stag_third_party_fuzzer VERSION ${STAG_CMAKE_VERSION} LANGUAGES C CXX)

set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)

find_package(LLVM REQUIRED CONFIG)
message(STATUS "[stag-fuzzer] LLVM ${LLVM_PACKAGE_VERSION} (${LLVM_DIR})")

# Embed Stag Standard Kit sources into fuzzer build
file(GLOB_RECURSE STAG_KIT_SOURCES CONFIGURE_DEPENDS "${STAG_ROOT}/kit/*.stag")
list(FILTER STAG_KIT_SOURCES EXCLUDE REGEX "/tests/")
set(STAG_EMBEDDED_KIT_CPP "${CMAKE_CURRENT_BINARY_DIR}/generated/EmbeddedKit.cpp")
add_custom_command(
    OUTPUT "${STAG_EMBEDDED_KIT_CPP}"
    COMMAND ${CMAKE_COMMAND}
        -DKIT_DIR=${STAG_ROOT}/kit
        -DOUT_FILE=${STAG_EMBEDDED_KIT_CPP}
        -P ${STAG_ROOT}/cmake/EmbedKit.cmake
    DEPENDS ${STAG_KIT_SOURCES} "${STAG_ROOT}/cmake/EmbedKit.cmake"
    COMMENT "Embedding Stag Standard Kit sources for 8-engine fuzzer ensemble"
    VERBATIM
)

set(STAG_COMPILER_SOURCES
    "${STAG_ROOT}/src/SourceManager.cpp"
    "${STAG_ROOT}/src/Diagnostics.cpp"
    "${STAG_ROOT}/src/Token.cpp"
    "${STAG_ROOT}/src/Lexer.cpp"
    "${STAG_ROOT}/src/Ast.cpp"
    "${STAG_ROOT}/src/Parser.cpp"
    "${STAG_ROOT}/src/Formatter.cpp"
    "${STAG_ROOT}/src/FormatConfig.cpp"
    "${STAG_ROOT}/src/CImporter.cpp"
    "${STAG_ROOT}/src/CHeaderGen.cpp"
    "${STAG_ROOT}/src/ModuleLoader.cpp"
    "${STAG_ROOT}/src/Type.cpp"
    "${STAG_ROOT}/src/CAbi.cpp"
    "${STAG_ROOT}/src/Hir.cpp"
    "${STAG_ROOT}/src/ConstEval.cpp"
    "${STAG_ROOT}/src/Sema.cpp"
    "${STAG_ROOT}/src/MemoryAnalysis.cpp"
    "${STAG_ROOT}/src/Z3MemoryVerifier.cpp"
    "${STAG_ROOT}/src/HintAnalysis.cpp"
    "${STAG_ROOT}/src/BuildCache.cpp"
    "${STAG_ROOT}/src/ParRuntime.cpp"
    "${STAG_ROOT}/src/CodeGen.cpp"
    "${STAG_ROOT}/src/Optimizer.cpp"
    "${STAG_ROOT}/src/Backend.cpp"
    "${STAG_ROOT}/src/Driver.cpp"
    "${STAG_EMBEDDED_KIT_CPP}"
)

add_library(stag_lib_fuzz STATIC ${STAG_COMPILER_SOURCES})
target_include_directories(stag_lib_fuzz PUBLIC "${STAG_ROOT}/include")
target_include_directories(stag_lib_fuzz SYSTEM PUBLIC ${LLVM_INCLUDE_DIRS})

separate_arguments(LLVM_DEFINITIONS_LIST NATIVE_COMMAND ${LLVM_DEFINITIONS})
target_compile_definitions(stag_lib_fuzz PUBLIC
    ${LLVM_DEFINITIONS_LIST}
    STAG_VERSION_STRING="${STAG_VERSION}"
    STAG_VERSION_MAJOR=${PROJECT_VERSION_MAJOR}
    STAG_VERSION_MINOR=${PROJECT_VERSION_MINOR}
    STAG_VERSION_PATCH=${PROJECT_VERSION_PATCH}
)

if(LLVM_LINK_LLVM_DYLIB)
    target_link_libraries(stag_lib_fuzz PUBLIC LLVM)
else()
    llvm_map_components_to_libnames(STAG_LLVM_LIBS
        core support irreader bitreader bitwriter linker passes target targetparser analysis mc asmparser asmprinter
        AllTargetsCodeGens AllTargetsAsmParsers AllTargetsDescs AllTargetsInfos
    )
    target_link_libraries(stag_lib_fuzz PUBLIC ${STAG_LLVM_LIBS})
endif()

find_path(STAG_LIBCLANG_INCLUDE_DIR
    NAMES clang-c/Index.h
    HINTS ${LLVM_INCLUDE_DIRS} "${LLVM_TOOLS_BINARY_DIR}/../include"
)
if(STAG_LIBCLANG_INCLUDE_DIR)
    target_include_directories(stag_lib_fuzz SYSTEM PUBLIC "${STAG_LIBCLANG_INCLUDE_DIR}")
    target_compile_definitions(stag_lib_fuzz PUBLIC STAG_HAS_LIBCLANG=1)
    if(NOT WIN32)
        target_link_libraries(stag_lib_fuzz PUBLIC ${CMAKE_DL_LIBS})
    endif()
else()
    target_compile_definitions(stag_lib_fuzz PUBLIC STAG_HAS_LIBCLANG=0)
endif()

# Instrument stag_lib_fuzz at -O2 with:
#   1) Clang SanitizerCoverage (8-bit edge counters + indirect-calls + trace-cmp)
#   2) Clang Source-Based Coverage (-fprofile-instr-generate -fcoverage-mapping)
#   3) UBSan Hardware Trap (-fsanitize=undefined -fsanitize-trap=undefined) for hunting C++ UB!
set(FUZZ_INSTR_FLAGS
    -O2
    -g
    -fno-omit-frame-pointer
    -fno-exceptions
    -fno-rtti
    -fsanitize=undefined
    -fsanitize-trap=undefined
    -fsanitize-coverage=inline-8bit-counters,indirect-calls,trace-cmp
    -fprofile-instr-generate
    -fcoverage-mapping
)
target_compile_options(stag_lib_fuzz PRIVATE ${FUZZ_INSTR_FLAGS})

# Compile third-party Google Honggfuzz mangler (`mangle.c`), AFL++ mutator (`afl_mutate_c.c`),
# AFL++ MOpt-Adaptive (`afl-fuzz-mopt-adaptive.c`), and HexHive Gramatron PDA engine!
add_library(honggfuzz_mangle OBJECT third_party/honggfuzz/mangle.c)
target_include_directories(honggfuzz_mangle PRIVATE
    "${CMAKE_CURRENT_SOURCE_DIR}/third_party/compat"
    "${CMAKE_CURRENT_SOURCE_DIR}/third_party/honggfuzz"
)
target_compile_options(honggfuzz_mangle PRIVATE -O2 -w)

add_library(aflpp_mutate OBJECT third_party/aflpp/afl_mutate_c.c)
target_include_directories(aflpp_mutate PRIVATE
    "${CMAKE_CURRENT_SOURCE_DIR}/third_party/compat"
    "${CMAKE_CURRENT_SOURCE_DIR}/third_party/aflpp"
)
target_compile_options(aflpp_mutate PRIVATE -O2 -w)

add_library(mopt_adaptive OBJECT third_party/mopt/afl-fuzz-mopt-adaptive.c)
target_include_directories(mopt_adaptive PRIVATE
    "${CMAKE_CURRENT_SOURCE_DIR}/third_party/compat"
    "${CMAKE_CURRENT_SOURCE_DIR}/third_party/mopt"
)
target_compile_options(mopt_adaptive PRIVATE -O2 -w)

add_library(gramatron_core OBJECT
    third_party/gramatron/gramfuzz-helpers.c
    third_party/gramatron/gramfuzz-mutators.c
    third_party/gramatron/gramfuzz-rng.c
    third_party/gramatron/gramfuzz-util.c
)
target_include_directories(gramatron_core PRIVATE
    "${CMAKE_CURRENT_SOURCE_DIR}/third_party/compat"
    "${CMAKE_CURRENT_SOURCE_DIR}/third_party/gramatron"
)
target_compile_options(gramatron_core PRIVATE -O2 -w)

if(WIN32)
    execute_process(
        COMMAND ${CMAKE_CXX_COMPILER} -print-resource-dir
        OUTPUT_VARIABLE CLANG_RESOURCE_DIR
        OUTPUT_STRIP_TRAILING_WHITESPACE
    )
    set(CLANG_RT_WIN_DIR "${CLANG_RESOURCE_DIR}/lib/windows")
    find_library(LIBFUZZER_RT
        NAMES libclang_rt.fuzzer-x86_64.a clang_rt.fuzzer-x86_64
        PATHS "${CLANG_RT_WIN_DIR}"
        REQUIRED
    )
    find_library(LLVM_PROFILE_RT
        NAMES libclang_rt.profile-x86_64.a clang_rt.profile-x86_64
        PATHS "${CLANG_RT_WIN_DIR}"
        REQUIRED
    )
    message(STATUS "[stag-fuzzer] Engine 1 (LLVM libFuzzer):   ${LIBFUZZER_RT}")
    message(STATUS "[stag-fuzzer] Engine 2 (Honggfuzz):        third_party/honggfuzz/mangle.c")
    message(STATUS "[stag-fuzzer] Engine 3 (AFL++):            third_party/aflpp/afl-mutations.h")
    message(STATUS "[stag-fuzzer] Engine 4 (MOpt + RedQueen):  third_party/mopt/afl-fuzz-mopt-adaptive.c")
    message(STATUS "[stag-fuzzer] Engine 5 (AutoTokens):       stag_fuzzer_autotokens.cpp")
    message(STATUS "[stag-fuzzer] Engine 6 (Gramatron + AST):  third_party/gramatron/gramfuzz-mutators.c")
    message(STATUS "[stag-fuzzer] Engine 7 (DiagSoundness):    stag_fuzzer_diag_soundness.cpp")
    message(STATUS "[stag-fuzzer] Engine 8 (CImport):          stag_fuzzer_cimport.cpp")
    message(STATUS "[stag-fuzzer] Profile RT (llvm-cov):       ${LLVM_PROFILE_RT}")

    add_library(fuzzer_mingw_shims OBJECT fuzzer_mingw_shims.cpp)
    target_compile_options(fuzzer_mingw_shims PRIVATE -O2 -fno-exceptions -fno-rtti)

    set(WIN_FUZZ_LINK_OPTS
        -fuse-ld=lld
        -Wl,-Xlink=-nodefaultlib:libclang_rt.ubsan_standalone.a
        -Wl,-Xlink=-nodefaultlib:libclang_rt.ubsan_standalone_cxx.a
    )

    # Engine #1: Official LLVM libFuzzer Worker
    add_executable(stag_fuzzer_libfuzzer
        stag_fuzzer_target.cpp
        $<TARGET_OBJECTS:fuzzer_mingw_shims>
    )
    target_compile_options(stag_fuzzer_libfuzzer PRIVATE
        -O2 -g -fno-omit-frame-pointer -fno-exceptions -fno-rtti
        -fsanitize-coverage=inline-8bit-counters,indirect-calls,trace-cmp
    )
    target_link_libraries(stag_fuzzer_libfuzzer PRIVATE
        stag_lib_fuzz "${LIBFUZZER_RT}" "${LLVM_PROFILE_RT}" psapi ws2_32 dbghelp
    )
    target_link_options(stag_fuzzer_libfuzzer PRIVATE ${WIN_FUZZ_LINK_OPTS})

    # Engine #2: Official Google Honggfuzz + Live SanCov Worker
    add_executable(stag_fuzzer_honggfuzz
        stag_fuzzer_honggfuzz.cpp
        $<TARGET_OBJECTS:honggfuzz_mangle>
        $<TARGET_OBJECTS:fuzzer_mingw_shims>
    )
    target_include_directories(stag_fuzzer_honggfuzz PRIVATE
        "${CMAKE_CURRENT_SOURCE_DIR}/third_party/compat"
        "${CMAKE_CURRENT_SOURCE_DIR}/third_party/honggfuzz"
    )
    target_compile_options(stag_fuzzer_honggfuzz PRIVATE -O2 -g -fno-omit-frame-pointer -fno-exceptions -fno-rtti)
    target_link_libraries(stag_fuzzer_honggfuzz PRIVATE stag_lib_fuzz "${LLVM_PROFILE_RT}" psapi ws2_32 dbghelp)
    target_link_options(stag_fuzzer_honggfuzz PRIVATE ${WIN_FUZZ_LINK_OPTS})

    # Engine #3: Official AFL++ (`AFLplusplus`) + Live SanCov Worker
    add_executable(stag_fuzzer_aflpp
        stag_fuzzer_aflpp.cpp
        $<TARGET_OBJECTS:aflpp_mutate>
        $<TARGET_OBJECTS:fuzzer_mingw_shims>
    )
    target_include_directories(stag_fuzzer_aflpp PRIVATE
        "${CMAKE_CURRENT_SOURCE_DIR}/third_party/compat"
        "${CMAKE_CURRENT_SOURCE_DIR}/third_party/aflpp"
    )
    target_compile_options(stag_fuzzer_aflpp PRIVATE -O2 -g -fno-omit-frame-pointer -fno-exceptions -fno-rtti -Wno-unused-function)
    target_link_libraries(stag_fuzzer_aflpp PRIVATE stag_lib_fuzz "${LLVM_PROFILE_RT}" psapi ws2_32 dbghelp)
    target_link_options(stag_fuzzer_aflpp PRIVATE ${WIN_FUZZ_LINK_OPTS})

    # Engine #4: Official AFL++ MOpt-Adaptive + RedQueen I2S CMP-Log Worker
    add_executable(stag_fuzzer_mopt_rq
        stag_fuzzer_mopt_rq.cpp
        $<TARGET_OBJECTS:mopt_adaptive>
        $<TARGET_OBJECTS:aflpp_mutate>
        $<TARGET_OBJECTS:fuzzer_mingw_shims>
    )
    target_include_directories(stag_fuzzer_mopt_rq PRIVATE
        "${CMAKE_CURRENT_SOURCE_DIR}/third_party/compat"
        "${CMAKE_CURRENT_SOURCE_DIR}/third_party/mopt"
        "${CMAKE_CURRENT_SOURCE_DIR}/third_party/aflpp"
    )
    target_compile_options(stag_fuzzer_mopt_rq PRIVATE -O2 -g -fno-omit-frame-pointer -fno-exceptions -fno-rtti -Wno-unused-function)
    target_link_libraries(stag_fuzzer_mopt_rq PRIVATE stag_lib_fuzz "${LLVM_PROFILE_RT}" psapi ws2_32 dbghelp)
    target_link_options(stag_fuzzer_mopt_rq PRIVATE ${WIN_FUZZ_LINK_OPTS})

    # Engine #5: AutoTokens Stag Token-Level Structural Fuzzer Worker
    add_executable(stag_fuzzer_autotokens
        stag_fuzzer_autotokens.cpp
        $<TARGET_OBJECTS:fuzzer_mingw_shims>
    )
    target_include_directories(stag_fuzzer_autotokens PRIVATE
        "${CMAKE_CURRENT_SOURCE_DIR}/third_party/compat"
    )
    target_compile_options(stag_fuzzer_autotokens PRIVATE -O2 -g -fno-omit-frame-pointer -fno-exceptions -fno-rtti)
    target_link_libraries(stag_fuzzer_autotokens PRIVATE stag_lib_fuzz "${LLVM_PROFILE_RT}" psapi ws2_32 dbghelp)
    target_link_options(stag_fuzzer_autotokens PRIVATE ${WIN_FUZZ_LINK_OPTS})

    # Engine #6: Official HexHive Gramatron PDA + Superion AST-Subtree Splicer Worker
    add_executable(stag_fuzzer_gramatron
        stag_fuzzer_gramatron.cpp
        $<TARGET_OBJECTS:gramatron_core>
        $<TARGET_OBJECTS:fuzzer_mingw_shims>
    )
    target_include_directories(stag_fuzzer_gramatron PRIVATE
        "${CMAKE_CURRENT_SOURCE_DIR}/third_party/compat"
        "${CMAKE_CURRENT_SOURCE_DIR}/third_party/gramatron"
    )
    target_compile_options(stag_fuzzer_gramatron PRIVATE -O2 -g -fno-omit-frame-pointer -fno-exceptions -fno-rtti)
    target_link_libraries(stag_fuzzer_gramatron PRIVATE stag_lib_fuzz "${LLVM_PROFILE_RT}" psapi ws2_32 dbghelp)
    target_link_options(stag_fuzzer_gramatron PRIVATE ${WIN_FUZZ_LINK_OPTS})

    # Engine #7: Diagnostic & Error-Path Soundness Fuzzer Worker
    add_executable(stag_fuzzer_diag_soundness
        stag_fuzzer_diag_soundness.cpp
        $<TARGET_OBJECTS:fuzzer_mingw_shims>
    )
    target_include_directories(stag_fuzzer_diag_soundness PRIVATE
        "${CMAKE_CURRENT_SOURCE_DIR}/third_party/compat"
    )
    target_compile_options(stag_fuzzer_diag_soundness PRIVATE -O2 -g -fno-omit-frame-pointer -fno-exceptions -fno-rtti)
    target_link_libraries(stag_fuzzer_diag_soundness PRIVATE stag_lib_fuzz "${LLVM_PROFILE_RT}" psapi ws2_32 dbghelp)
    target_link_options(stag_fuzzer_diag_soundness PRIVATE ${WIN_FUZZ_LINK_OPTS})

    # Engine #8: Brutal CImport (`use c` + libclang + C ABI + Z3 Boundary) Fuzzer Worker
    add_executable(stag_fuzzer_cimport
        stag_fuzzer_cimport.cpp
        $<TARGET_OBJECTS:fuzzer_mingw_shims>
    )
    target_include_directories(stag_fuzzer_cimport PRIVATE
        "${CMAKE_CURRENT_SOURCE_DIR}/third_party/compat"
    )
    target_compile_options(stag_fuzzer_cimport PRIVATE -O2 -g -fno-omit-frame-pointer -fno-exceptions -fno-rtti)
    target_link_libraries(stag_fuzzer_cimport PRIVATE stag_lib_fuzz "${LLVM_PROFILE_RT}" psapi ws2_32 dbghelp)
    target_link_options(stag_fuzzer_cimport PRIVATE ${WIN_FUZZ_LINK_OPTS})
else()
    add_executable(stag_fuzzer_libfuzzer stag_fuzzer_target.cpp)
    target_compile_options(stag_fuzzer_libfuzzer PRIVATE -O2 -g -fno-exceptions -fno-rtti -fsanitize=fuzzer-no-link)
    target_link_libraries(stag_fuzzer_libfuzzer PRIVATE stag_lib_fuzz)
    target_link_options(stag_fuzzer_libfuzzer PRIVATE -fsanitize=fuzzer -fprofile-instr-generate)

    add_executable(stag_fuzzer_honggfuzz stag_fuzzer_honggfuzz.cpp $<TARGET_OBJECTS:honggfuzz_mangle>)
    target_include_directories(stag_fuzzer_honggfuzz PRIVATE "${CMAKE_CURRENT_SOURCE_DIR}/third_party/compat" "${CMAKE_CURRENT_SOURCE_DIR}/third_party/honggfuzz")
    target_compile_options(stag_fuzzer_honggfuzz PRIVATE -O2 -g -fno-exceptions -fno-rtti)
    target_link_libraries(stag_fuzzer_honggfuzz PRIVATE stag_lib_fuzz)
    target_link_options(stag_fuzzer_honggfuzz PRIVATE -fprofile-instr-generate)

    add_executable(stag_fuzzer_aflpp stag_fuzzer_aflpp.cpp $<TARGET_OBJECTS:aflpp_mutate>)
    target_include_directories(stag_fuzzer_aflpp PRIVATE "${CMAKE_CURRENT_SOURCE_DIR}/third_party/compat" "${CMAKE_CURRENT_SOURCE_DIR}/third_party/aflpp")
    target_compile_options(stag_fuzzer_aflpp PRIVATE -O2 -g -fno-exceptions -fno-rtti -Wno-unused-function)
    target_link_libraries(stag_fuzzer_aflpp PRIVATE stag_lib_fuzz)
    target_link_options(stag_fuzzer_aflpp PRIVATE -fprofile-instr-generate)

    add_executable(stag_fuzzer_mopt_rq stag_fuzzer_mopt_rq.cpp $<TARGET_OBJECTS:mopt_adaptive> $<TARGET_OBJECTS:aflpp_mutate>)
    target_include_directories(stag_fuzzer_mopt_rq PRIVATE "${CMAKE_CURRENT_SOURCE_DIR}/third_party/compat" "${CMAKE_CURRENT_SOURCE_DIR}/third_party/mopt" "${CMAKE_CURRENT_SOURCE_DIR}/third_party/aflpp")
    target_compile_options(stag_fuzzer_mopt_rq PRIVATE -O2 -g -fno-exceptions -fno-rtti -Wno-unused-function)
    target_link_libraries(stag_fuzzer_mopt_rq PRIVATE stag_lib_fuzz)
    target_link_options(stag_fuzzer_mopt_rq PRIVATE -fprofile-instr-generate)

    add_executable(stag_fuzzer_autotokens stag_fuzzer_autotokens.cpp)
    target_include_directories(stag_fuzzer_autotokens PRIVATE "${CMAKE_CURRENT_SOURCE_DIR}/third_party/compat")
    target_compile_options(stag_fuzzer_autotokens PRIVATE -O2 -g -fno-exceptions -fno-rtti)
    target_link_libraries(stag_fuzzer_autotokens PRIVATE stag_lib_fuzz)
    target_link_options(stag_fuzzer_autotokens PRIVATE -fprofile-instr-generate)

    add_executable(stag_fuzzer_gramatron stag_fuzzer_gramatron.cpp $<TARGET_OBJECTS:gramatron_core>)
    target_include_directories(stag_fuzzer_gramatron PRIVATE "${CMAKE_CURRENT_SOURCE_DIR}/third_party/compat" "${CMAKE_CURRENT_SOURCE_DIR}/third_party/gramatron")
    target_compile_options(stag_fuzzer_gramatron PRIVATE -O2 -g -fno-exceptions -fno-rtti)
    target_link_libraries(stag_fuzzer_gramatron PRIVATE stag_lib_fuzz)
    target_link_options(stag_fuzzer_gramatron PRIVATE -fprofile-instr-generate)

    add_executable(stag_fuzzer_diag_soundness stag_fuzzer_diag_soundness.cpp)
    target_include_directories(stag_fuzzer_diag_soundness PRIVATE "${CMAKE_CURRENT_SOURCE_DIR}/third_party/compat")
    target_compile_options(stag_fuzzer_diag_soundness PRIVATE -O2 -g -fno-exceptions -fno-rtti)
    target_link_libraries(stag_fuzzer_diag_soundness PRIVATE stag_lib_fuzz)
    target_link_options(stag_fuzzer_diag_soundness PRIVATE -fprofile-instr-generate)

    add_executable(stag_fuzzer_cimport stag_fuzzer_cimport.cpp)
    target_include_directories(stag_fuzzer_cimport PRIVATE "${CMAKE_CURRENT_SOURCE_DIR}/third_party/compat")
    target_compile_options(stag_fuzzer_cimport PRIVATE -O2 -g -fno-exceptions -fno-rtti)
    target_link_libraries(stag_fuzzer_cimport PRIVATE stag_lib_fuzz)
    target_link_options(stag_fuzzer_cimport PRIVATE -fprofile-instr-generate)
endif()

# Native C++20 8-Engine Multi-Core Cooperative Orchestrator
add_executable(stag-fuzz-hunter stag_fuzz_hunter.cpp)
target_compile_options(stag-fuzz-hunter PRIVATE -O2 -Wall -Wextra)
if(WIN32)
    target_link_libraries(stag-fuzz-hunter PRIVATE psapi)
endif()
