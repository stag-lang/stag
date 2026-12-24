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

if(NOT DEFINED STAG_VERSION OR "${STAG_VERSION}" STREQUAL "")
    file(STRINGS "${CMAKE_CURRENT_SOURCE_DIR}/VERSION" _stag_ver_lines LIMIT_COUNT 1)
    list(GET _stag_ver_lines 0 STAG_VERSION)
endif()
string(STRIP "${STAG_VERSION}" STAG_VERSION)
string(REGEX REPLACE "-.*$" "" STAG_CMAKE_VERSION "${STAG_VERSION}")
project(stag VERSION ${STAG_CMAKE_VERSION} LANGUAGES C CXX)

set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)
set(CMAKE_EXPORT_COMPILE_COMMANDS ON)

find_package(LLVM REQUIRED CONFIG)
message(STATUS "Found LLVM ${LLVM_PACKAGE_VERSION} in ${LLVM_DIR}")

if(LLVM_VERSION_MAJOR LESS 20)
    message(FATAL_ERROR "Stag requires LLVM 20 or newer (found ${LLVM_PACKAGE_VERSION})")
endif()

option(STAG_ENABLE_UBSAN_TRAP "Enable -fsanitize=undefined -fsanitize-trap=undefined" OFF)
option(STAG_BUILD_TESTS "Build unit, integration, and fuzz tests" ON)
option(STAG_STATIC_LLVM "Link static LLVM component libraries instead of libLLVM shared library" OFF)

file(GLOB_RECURSE STAG_KIT_SOURCES CONFIGURE_DEPENDS "${CMAKE_CURRENT_SOURCE_DIR}/kit/*.stag")
list(FILTER STAG_KIT_SOURCES EXCLUDE REGEX "/tests/")
set(STAG_EMBEDDED_KIT_CPP "${CMAKE_CURRENT_BINARY_DIR}/generated/EmbeddedKit.cpp")
add_custom_command(
    OUTPUT "${STAG_EMBEDDED_KIT_CPP}"
    COMMAND ${CMAKE_COMMAND}
        -DKIT_DIR=${CMAKE_CURRENT_SOURCE_DIR}/kit
        -DOUT_FILE=${STAG_EMBEDDED_KIT_CPP}
        -P ${CMAKE_CURRENT_SOURCE_DIR}/cmake/EmbedKit.cmake
    DEPENDS ${STAG_KIT_SOURCES} "${CMAKE_CURRENT_SOURCE_DIR}/cmake/EmbedKit.cmake"
    COMMENT "Embedding Stag Standard Kit sources into compiler binary"
    VERBATIM
)

add_library(stag_lib STATIC
    src/SourceManager.cpp
    src/Diagnostics.cpp
    src/Token.cpp
    src/Lexer.cpp
    src/Ast.cpp
    src/Parser.cpp
    src/Formatter.cpp
    src/FormatConfig.cpp
    src/CImporter.cpp
    src/CHeaderGen.cpp
    src/ModuleLoader.cpp
    src/Type.cpp
    src/CAbi.cpp
    src/Hir.cpp
    src/ConstEval.cpp
    src/Sema.cpp
    src/MemoryAnalysis.cpp
    src/Z3MemoryVerifier.cpp
    src/HintAnalysis.cpp
    src/ParRuntime.cpp
    src/CodeGen.cpp
    src/Optimizer.cpp
    src/BuildCache.cpp
    src/Backend.cpp
    src/Driver.cpp
    src/LspServer.cpp
    src/StagApi.cpp
    "${STAG_EMBEDDED_KIT_CPP}"
)

target_compile_definitions(stag_lib PUBLIC
    STAG_VERSION_STRING="${STAG_VERSION}"
    STAG_VERSION_MAJOR=${PROJECT_VERSION_MAJOR}
    STAG_VERSION_MINOR=${PROJECT_VERSION_MINOR}
    STAG_VERSION_PATCH=${PROJECT_VERSION_PATCH}
)

target_include_directories(stag_lib
    PUBLIC
        ${CMAKE_CURRENT_SOURCE_DIR}/include
)
target_include_directories(stag_lib
    SYSTEM PUBLIC
        ${LLVM_INCLUDE_DIRS}
)

separate_arguments(LLVM_DEFINITIONS_LIST NATIVE_COMMAND ${LLVM_DEFINITIONS})
target_compile_definitions(stag_lib PUBLIC ${LLVM_DEFINITIONS_LIST})

if(LLVM_LINK_LLVM_DYLIB AND NOT STAG_STATIC_LLVM)
    target_link_libraries(stag_lib PUBLIC LLVM)
else()
    llvm_map_components_to_libnames(STAG_LLVM_LIBS
        core support irreader bitreader bitwriter linker transformutils passes target targetparser
        analysis mc asmparser asmprinter
        AllTargetsCodeGens AllTargetsAsmParsers AllTargetsDescs AllTargetsInfos
    )
    target_link_libraries(stag_lib PUBLIC ${STAG_LLVM_LIBS})
endif()

# Discover libclang C API headers (<clang-c/Index.h>) for native C header/module imports (`use c "..."`).
# libclang is loaded dynamically at runtime (LoadLibraryA / dlopen) so stagc remains a standalone binary
# with zero load-time dependency on libclang.dll / libclang.so / libclang.dylib.
find_path(STAG_LIBCLANG_INCLUDE_DIR
    NAMES clang-c/Index.h
    HINTS ${LLVM_INCLUDE_DIRS} "${LLVM_TOOLS_BINARY_DIR}/../include"
)
if(STAG_LIBCLANG_INCLUDE_DIR)
    message(STATUS "Found libclang headers: ${STAG_LIBCLANG_INCLUDE_DIR} (loaded dynamically at runtime)")
    target_include_directories(stag_lib SYSTEM PUBLIC "${STAG_LIBCLANG_INCLUDE_DIR}")
    target_compile_definitions(stag_lib PUBLIC STAG_HAS_LIBCLANG=1)
    if(NOT WIN32)
        target_link_libraries(stag_lib PUBLIC ${CMAKE_DL_LIBS})
    endif()
else()
    message(WARNING "libclang headers (<clang-c/Index.h>) not found; direct C header import (`use c`) will be unavailable")
    target_compile_definitions(stag_lib PUBLIC STAG_HAS_LIBCLANG=0)
endif()

if(CMAKE_CXX_COMPILER_ID MATCHES "Clang|GNU")
    target_compile_options(stag_lib PRIVATE
        -Wall
        -Wextra
        -Wpedantic
        -Wconversion
        -Wsign-conversion
        -Wshadow
        -Wnon-virtual-dtor
        -fno-exceptions
    )
    if(NOT LLVM_ENABLE_RTTI)
        target_compile_options(stag_lib PUBLIC -fno-rtti)
    endif()
    if(STAG_ENABLE_UBSAN_TRAP)
        target_compile_options(stag_lib PUBLIC -fsanitize=undefined -fsanitize-trap=undefined)
        target_link_options(stag_lib PUBLIC -fsanitize=undefined -fsanitize-trap=undefined)
    endif()
elseif(MSVC)
    target_compile_options(stag_lib PRIVATE /W4 /EHs-c-)
endif()

add_executable(stagc src/main.cpp)
target_link_libraries(stagc PRIVATE stag_lib)
if(CMAKE_CXX_COMPILER_ID MATCHES "Clang|GNU")
    target_compile_options(stagc PRIVATE
        -Wall -Wextra -Wpedantic -Wconversion -Wsign-conversion -fno-exceptions
    )
endif()

add_executable(stag-lsp src/LspMain.cpp)
target_link_libraries(stag-lsp PRIVATE stag_lib)
if(CMAKE_CXX_COMPILER_ID MATCHES "Clang|GNU")
    target_compile_options(stag-lsp PRIVATE
        -Wall -Wextra -Wpedantic -Wconversion -Wsign-conversion -fno-exceptions
    )
endif()

if(STAG_BUILD_TESTS)
    enable_testing()

    function(stag_add_test target_name)
        add_executable(${target_name} ${ARGN})
        target_link_libraries(${target_name} PRIVATE stag_lib)
        target_include_directories(${target_name} PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/tests)
        if(CMAKE_CXX_COMPILER_ID MATCHES "Clang|GNU")
            target_compile_options(${target_name} PRIVATE
                -Wall -Wextra -Wpedantic -fno-exceptions
            )
        endif()
        add_test(NAME ${target_name} COMMAND ${target_name})
    endfunction()

    stag_add_test(stag_unit_tests
        tests/UnitTestMain.cpp
        tests/LexerTests.cpp
        tests/ParserTests.cpp
        tests/SemaTests.cpp
        tests/CodeGenTests.cpp
        tests/LspTests.cpp
        tests/ApiTests.cpp
    )
    target_compile_definitions(stag_unit_tests PRIVATE
        STAG_SOURCE_DIR="${CMAKE_SOURCE_DIR}"
    )

    stag_add_test(stag_e2e_tests
        tests/EndToEndTests.cpp
    )
    target_compile_definitions(stag_e2e_tests PRIVATE
        STAGC_EXECUTABLE_PATH="$<TARGET_FILE:stagc>"
        STAG_SOURCE_DIR="${CMAKE_CURRENT_SOURCE_DIR}"
    )

    stag_add_test(stag_fuzz_tests
        tests/FuzzTests.cpp
    )
endif()
