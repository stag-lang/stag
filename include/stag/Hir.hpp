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

#pragma once

#include "stag/Ast.hpp"
#include "stag/ConstValue.hpp"
#include "stag/SourceManager.hpp"
#include "stag/Type.hpp"

#include <cstdint>
#include <limits>
#include <memory>
#include <optional>
#include <ostream>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace stag::hir {

using FnId = uint32_t;
using LocalId = uint32_t;
using LoopId = uint32_t;
using GlobalId = uint32_t;
using ZoneId = uint32_t;
using DispatchId = uint32_t;

inline constexpr FnId kInvalidFnId = std::numeric_limits<uint32_t>::max();
inline constexpr LocalId kInvalidLocalId = std::numeric_limits<uint32_t>::max();
inline constexpr LoopId kInvalidLoopId = std::numeric_limits<uint32_t>::max();
inline constexpr GlobalId kInvalidGlobalId = std::numeric_limits<uint32_t>::max();
inline constexpr ZoneId kInvalidZoneId = std::numeric_limits<uint32_t>::max();
inline constexpr DispatchId kInvalidDispatchId = std::numeric_limits<uint32_t>::max();

struct Expr;
using ExprPtr = std::unique_ptr<Expr>;

struct IntConst {
    uint64_t bits = 0;
};

struct FloatConst {
    double value = 0.0;
};

struct BoolConst {
    bool value = false;
};

struct UnitConst {};

struct NullConst {};

struct StrConst {
    std::string value;
};

struct LocalRef {
    LocalId local = kInvalidLocalId;
    bool isMove = false; // True when reading a Drop-needing local by value (clears its drop flag)
};

struct GlobalRef {
    GlobalId global = kInvalidGlobalId;
};

struct FnRef {
    FnId fn = kInvalidFnId;
};

struct UnaryExpr {
    ast::UnaryOp op = ast::UnaryOp::Neg;
    ExprPtr operand;
};

struct AddrOfExpr {
    ExprPtr operand;
    bool allowRvalueTemp = false; // True for implicit `&self` borrow on an rvalue receiver
};

struct DerefExpr {
    ExprPtr operand;
};

struct FieldAccessExpr {
    ExprPtr base;
    RecordId recordId = kInvalidRecordId;
    uint32_t fieldIndex = 0;
    bool autoDeref = false;
};

struct TupleLitExpr {
    std::vector<ExprPtr> elements;
};

struct TupleIndexExpr {
    ExprPtr base;
    uint32_t index = 0;
    bool autoDeref = false;
};

struct SlicePropExpr {
    ExprPtr base;
    bool isPtr = false; // false = .len (i64), true = .ptr (^T / *mut T)
    bool autoDeref = false;
};

struct IndexExpr {
    ExprPtr base;
    ExprPtr index;
    TypeId containerType = TypeRegistry::kError; // [N]T, []T, []mut T, or str
    bool autoDeref = false;
};

struct SliceExpr {
    ExprPtr base;
    ExprPtr start; // optional (null => 0)
    ExprPtr end;   // optional (null => base len)
    TypeId baseContainerType = TypeRegistry::kError; // [N]T, []T, []mut T, or str
    bool autoDeref = false;
    bool inclusive = false;
};

struct RecordLitExpr {
    RecordId recordId = kInvalidRecordId;
    std::vector<std::pair<uint32_t, ExprPtr>> fieldInits;
};

struct ChoiceLitExpr {
    ChoiceId choiceId = kInvalidChoiceId;
    uint32_t variantIndex = 0;
    ExprPtr tuplePayload;                                  // Valid when Tuple variant
    std::vector<std::pair<uint32_t, ExprPtr>> fieldInits;  // Valid when Record variant
};

struct ArrayLitExpr {
    std::vector<ExprPtr> elements;
};

struct ArrayRepeatExpr {
    ExprPtr value;
    uint64_t count = 0;
};

struct BinaryExpr {
    ast::BinaryOp op = ast::BinaryOp::Add;
    ExprPtr lhs;
    ExprPtr rhs;
};

struct AssignExpr {
    ast::AssignOp op = ast::AssignOp::Assign;
    ExprPtr target;
    ExprPtr value;
};

struct CastExpr {
    ExprPtr expr;
    TypeId targetType = TypeRegistry::kError;
};

struct CallExpr {
    FnId callee = kInvalidFnId;
    std::vector<ExprPtr> args;
};

struct IndirectCallExpr {
    ExprPtr callee;
    std::vector<ExprPtr> args;
    bool isExtern = false;
    bool isVariadic = false;
    CallingConv callingConv = CallingConv::Stag;
};

struct BindingStmt {
    LocalId local = kInvalidLocalId;
    ExprPtr init;
};

struct ExprStmt {
    ExprPtr expr;
};

struct DeferStmt {
    ExprPtr action;
    bool isErrDefer = false;
    std::optional<LocalId> errBindLocal;
};

struct Stmt {
    std::variant<BindingStmt, ExprStmt, DeferStmt> node;
    Span span;
};

struct BlockExpr {
    std::vector<Stmt> stmts;
    ExprPtr tail;
    bool isTrusted = false;
    bool isCritical = false;
};

enum class HintSource : uint8_t {
    None = 0,
    Auto,
    Manual,
};

enum class InlineHintKind : uint8_t {
    None = 0,
    Inline,
    NoInline,
};

enum class TempHintKind : uint8_t {
    None = 0,
    Hot,
    Cold,
};

enum class BranchHintKind : uint8_t {
    None = 0,
    Likely,
    Unlikely,
};

enum class VecHintKind : uint8_t {
    None = 0,
    Vectorize,
    NoVectorize,
};

enum class UnrollHintKind : uint8_t {
    None = 0,
    Full,
    Count,
    Disable,
};

enum class ParHintKind : uint8_t {
    None = 0,
    Parallel,
    NoParallel,
};

struct FnHints {
    InlineHintKind inlineHint = InlineHintKind::None;
    HintSource inlineSource = HintSource::None;
    Span inlineSpan;
    TempHintKind tempHint = TempHintKind::None;
    HintSource tempSource = HintSource::None;
    Span tempSpan;
    bool pureHint = false;
    HintSource pureSource = HintSource::None;
    Span pureSpan;
    bool trustedHint = false;
    Span trustedSpan;
    bool criticalHint = false;
    Span criticalSpan;
};

struct LoopHints {
    VecHintKind vecHint = VecHintKind::None;
    HintSource vecSource = HintSource::None;
    Span vecSpan;
    UnrollHintKind unrollHint = UnrollHintKind::None;
    int64_t unrollCount = 0;
    HintSource unrollSource = HintSource::None;
    Span unrollSpan;
    ParHintKind parHint = ParHintKind::None;
    HintSource parSource = HintSource::None;
    Span parSpan;
};

struct BranchHints {
    BranchHintKind kind = BranchHintKind::None;
    HintSource source = HintSource::None;
    Span span;
};

struct IfExpr {
    ExprPtr condition;
    ExprPtr thenBranch;
    ExprPtr elseBranch;
    BranchHints hints;
};

struct WhenArm {
    bool isElse = false;
    ExprPtr condition;
    ExprPtr body;
    Span span;
};

struct WhenExpr {
    std::vector<WhenArm> arms;
};

enum class MatchArmKind : uint8_t {
    Else,
    Int,
    Bool,
    Str,
    ChoiceVariant,
};

struct MatchArm {
    MatchArmKind kind = MatchArmKind::Else;
    uint64_t intBits = 0;
    bool boolVal = false;
    std::string strVal;
    ChoiceId choiceId = kInvalidChoiceId;
    uint32_t variantIndex = 0;
    std::optional<LocalId> tupleBindLocal;
    bool tupleBindDeref = false;
    std::vector<std::pair<uint32_t, LocalId>> recordFieldBinds;
    ExprPtr body;
    Span span;
};

struct WhenMatchExpr {
    ExprPtr subject;
    std::vector<MatchArm> arms;
    bool borrowsSubject = false;
    bool isTryColdErr = false; // True when lowered from postfix `?`: arm 0 is hot Ok/Some, arm 1 is cold Err/None
};

enum class ParMode : uint8_t {
    Off = 0,      // Single-threaded codegen (default)
    Auto,         // Static + dynamic cost-model smart parallelization
    Force,        // Parallelize all mathematically proved safe loops (min_trips=2)
    Autotune,     // Host hardware calibration + online per-site A/B empirical autotuner
};

enum class ParallelKind : uint8_t {
    Unknown = 0,
    Independent, // Bernstein-proved: disjoint writes & no loop-carried dependence
    Reduction,   // Independent + exact associative integer monoid reductions
    Sequential,  // Proven sequential with witness reason
};

enum class ReductionOpKind : uint8_t {
    Add = 0, // Handles +=, -=, acc = acc + x, acc = acc - x (Abelian group, identity 0, fold +)
    Mul,
    BitAnd,
    BitOr,
    BitXor,
    Min,
    Max,
    BoolAnd, // Handles &&=, acc = acc && c, sticky `if !c: acc = false` (identity true, fold &&)
    BoolOr,  // Handles ||=, acc = acc || c, sticky `if c: acc = true` (identity false, fold ||)
};

struct ReductionInfo {
    LocalId local = kInvalidLocalId;
    std::string localName;
    TypeId type = TypeRegistry::kI64;
    ReductionOpKind op = ReductionOpKind::Add;
};

struct LoopExpr;

struct RuntimeAliasPair {
    LocalId lhs = kInvalidLocalId;
    LocalId rhs = kInvalidLocalId;
};

struct LoopParallelCert {
    LoopId loopId = kInvalidLoopId;
    ParallelKind kind = ParallelKind::Unknown;
    LocalId counterVar = kInvalidLocalId;
    LocalId inductionVar = kInvalidLocalId;
    std::string inductionVarName;
    TypeId counterType = TypeRegistry::kI64;
    bool isInclusive = false;
    bool isDescending = false;     // True for countdown loops (`i > end` / `i >= end` with `i -= step`)
    bool condCounterOnRhs = false; // True when condition is `bound > i` / `bound < i`
    bool stepBeforeBody = false;   // True for `for` loops (step runs before user body -> `continue` safe)
    bool isIrregular = false;      // True for unbalanced/triangular/branch-skewed/CSR loops -> guided stealing
    int64_t step = 1;
    uint64_t estimatedIterCost = 0;
    uint64_t minTripsThreshold = 0;
    std::optional<int64_t> constTripCount;
    std::optional<int64_t> constStart;
    bool isOutermostParallel = false;
    bool willParallelize = false;
    uint32_t parSiteId = 0;
    // 2D rectangular loop collapse (`for i in 0..R: for j in 0..C:` -> flat `[0, R*C)`):
    bool isCollapsed2D = false;
    LoopId collapsedInnerLoopId = kInvalidLoopId;
    LocalId innerCounterVar = kInvalidLocalId;
    LocalId innerInductionVar = kInvalidLocalId;
    TypeId innerCounterType = TypeRegistry::kI64;
    bool innerIsInclusive = false;
    bool innerIsDescending = false;
    bool innerCondCounterOnRhs = false;
    bool innerStepBeforeBody = false;
    int64_t innerStep = 1;
    const Expr *innerInitExpr = nullptr;
    const Expr *innerBoundExpr = nullptr;
    const LoopExpr *innerLoopPtr = nullptr;
    std::vector<ReductionInfo> reductions;
    std::vector<LocalId> capturedOuterLocals;
    std::vector<RuntimeAliasPair> runtimeAliasChecks;
    LocalId inclusiveDoneVar = kInvalidLocalId;
    const Expr *explicitBoundExpr = nullptr;
    std::string witnessReason;
};

struct LoopExpr {
    LoopId id = kInvalidLoopId;
    ExprPtr condition;
    ExprPtr body;
    ParallelKind parallelKind = ParallelKind::Unknown;
    std::optional<LoopParallelCert> parCert;
    LoopHints hints;
    std::vector<ExprPtr> invariants;      // @invariant(bool_expr)
    std::vector<ExprPtr> decreases;       // @decreases(int_expr)
};

struct BreakExpr {
    LoopId target = kInvalidLoopId;
    ExprPtr value;
};

struct ContinueExpr {
    LoopId target = kInvalidLoopId;
};

struct ReturnExpr {
    ExprPtr value;
    bool isMustTail = false;
};

struct DispatchArm {
    std::string label;
    ExprPtr body;
    Span span;
};

struct DispatchExpr {
    DispatchId id = kInvalidDispatchId;
    LoopId breakLoopId = kInvalidLoopId; // Enables `break [val]` to exit dispatch cleanly
    ExprPtr indexExpr;
    std::vector<DispatchArm> arms; // Ordered identically to target list [0..K-1]
};

struct JumpExpr {
    DispatchId targetDispatch = kInvalidDispatchId;
    ExprPtr target;
    bool isAddr = false;
};

struct DispatchAddrExpr {
    DispatchId targetDispatch = kInvalidDispatchId;
    uint32_t armIndex = 0;
};

struct AsmExpr {
    std::string asmTemplate;
    std::string constraints;
    std::vector<ExprPtr> inputs;
    std::vector<TypeId> outputTypes; // 0 = unit, 1 = scalar/vec, >1 = tuple of outputs
    bool hasOutput = false;
    bool hasSideEffects = false;
    bool isAlignStack = false;
    bool isIntelDialect = false;
};

struct PtrOffsetExpr {
    ExprPtr base;
    ExprPtr offset; // i64 signed element count
    TypeId pointeeType = TypeRegistry::kError;
};

enum class IntrinsicKind : uint8_t {
    SliceFromRaw,
    StrFromRaw,
    PtrRead,
    PtrWrite,
    DropInPlace,
    Forget,
    MemCopy,
    MemMove,
    MemSet,
    Trap,
    MathSqrt,
    MathAbs,
    MathFloor,
    MathCeil,
    MathRound,
    MathTrunc,
    MathFma,
    MathMin,
    MathMax,
    MathSin,
    MathCos,
    MathExp,
    MathLog,
    MathLog10,
    MathPow,

    // Low-level opt-in hardware & systems intrinsics (--unsafe)
    // 1. Raw unaligned / volatile / non-temporal memory access
    PtrReadUnaligned,
    PtrWriteUnaligned,
    PtrReadVolatile,
    PtrWriteVolatile,
    PtrReadNonTemporal,
    PtrWriteNonTemporal,
    MemZeroSecure,

    // 2. Hardware hints, optimizer assertions, and barriers
    PrefetchRead,
    PrefetchWrite,
    Assume,
    AssumeAligned,
    AssumeRange,
    UnreachableUnchecked,
    ExpectLikely,
    ExpectUnlikely,
    CpuPause,
    CompilerFence,
    MemoryFence,
    BlackBox,
    SelectBranchless,
    CtSelect,

    // 3. Bit-manipulation & zero-cost bit reinterpretation
    BitClz,
    BitCtz,
    BitPopcnt,
    BitBswap,
    BitReverse,
    BitRotl,
    BitRotr,
    BitPdep,
    BitPext,
    BitCast,

    // 4. Native SIMD vector operations
    SimdSplat,
    SimdFromArray,
    SimdToArray,
    SimdLoad,
    SimdLoadUnaligned,
    SimdStore,
    SimdStoreUnaligned,
    SimdStoreNonTemporal,
    SimdEq,
    SimdNe,
    SimdLt,
    SimdLe,
    SimdGt,
    SimdGe,
    SimdSelect,
    SimdBitmask,
    SimdAny,
    SimdAll,
    SimdFma,
    SimdSqrt,
    SimdAbs,
    SimdMin,
    SimdMax,
    SimdFloor,
    SimdCeil,
    SimdAddSat,
    SimdSubSat,
    SimdReduceAdd,
    SimdReduceMul,
    SimdReduceMin,
    SimdReduceMax,
    SimdReduceAnd,
    SimdReduceOr,
    SimdReduceXor,
    SimdShuffle,
    SimdBitcast,
    SimdGather,
    SimdScatter,

    // 5. Lock-free hardware atomics
    AtomicLoadSeqCst,
    AtomicLoadAcquire,
    AtomicLoadRelaxed,
    AtomicStoreSeqCst,
    AtomicStoreRelease,
    AtomicStoreRelaxed,
    AtomicCasSeqCst,
    AtomicXchgSeqCst,
    AtomicFetchAdd,
    AtomicFetchSub,
    AtomicFetchAnd,
    AtomicFetchOr,
    AtomicFetchXor,

    // 6. Zero-cost error return trace (thread-local 16-slot ring buffer, cold path only)
    ErrorTracePush,
    ErrorTraceDepth,
    ErrorTraceClear,
    ErrorTraceFile,
    ErrorTraceLine,
    ErrorTraceFunc,
};

struct IntrinsicExpr {
    IntrinsicKind kind = IntrinsicKind::Trap;
    TypeId elemType = TypeRegistry::kError;
    std::vector<ExprPtr> args;
    std::vector<int64_t> intImmediates; // Compile-time constants (locality, align, shuffle mask, range)

    IntrinsicExpr() = default;
    IntrinsicExpr(IntrinsicKind k, TypeId e, std::vector<ExprPtr> a,
                  std::vector<int64_t> imm = {})
        : kind(k), elemType(e), args(std::move(a)), intImmediates(std::move(imm)) {}
};

enum class ZoneOpKind : uint8_t {
    New,         // z.new(val) -> *mut T
    AllocZeroed, // z.alloc[T](n) -> []mut T
    Fill,        // z.fill[T](n, val) -> []mut T
    CopySlice,   // z.copy_slice(s) -> []mut T
    Used,        // z.used() -> i64
};

struct ZoneExpr {
    ZoneId id = kInvalidZoneId;
    LocalId handleLocal = kInvalidLocalId;
    std::string name;
    ExprPtr body;
};

struct ZoneOpExpr {
    ZoneId zoneId = kInvalidZoneId;
    LocalId handleLocal = kInvalidLocalId;
    ZoneOpKind kind = ZoneOpKind::New;
    TypeId elemType = TypeRegistry::kError;
    ExprPtr arg0;
    ExprPtr arg1;
};

// Built-in pure proof-contract predicates (zero runtime codegen; evaluated in Z3).
enum class ContractPredKind : uint8_t {
    Old = 0,     // old(expr) inside @ensures
    ValidPtr,    // valid_ptr(p)
    ValidRange,  // valid_range(p, n)
    Disjoint,    // disjoint(p1, n1, p2, n2)
    SameAlloc,   // same_alloc(p1, p2)
    InBounds,    // in_bounds(p, idx)
};

struct ContractPredExpr {
    ContractPredKind kind = ContractPredKind::ValidPtr;
    std::vector<ExprPtr> args;
};

// Inline formal proof checkpoint `@assert(bool_expr)` (zero runtime codegen).
struct ProofAssertExpr {
    ExprPtr condition;
};

// Bounded universal quantifier `forall(i in lo..hi, pred)` inside formal contracts.
struct ForallExpr {
    LocalId varLocal = kInvalidLocalId;
    ExprPtr start;
    ExprPtr end;
    bool inclusive = false;
    ExprPtr body;
};

using ExprVariant = std::variant<
    IntConst,
    FloatConst,
    BoolConst,
    UnitConst,
    NullConst,
    StrConst,
    LocalRef,
    GlobalRef,
    FnRef,
    UnaryExpr,
    AddrOfExpr,
    DerefExpr,
    FieldAccessExpr,
    TupleLitExpr,
    TupleIndexExpr,
    SlicePropExpr,
    IndexExpr,
    SliceExpr,
    RecordLitExpr,
    ChoiceLitExpr,
    ArrayLitExpr,
    ArrayRepeatExpr,
    BinaryExpr,
    AssignExpr,
    CastExpr,
    CallExpr,
    IndirectCallExpr,
    BlockExpr,
    IfExpr,
    WhenExpr,
    WhenMatchExpr,
    LoopExpr,
    BreakExpr,
    ContinueExpr,
    ReturnExpr,
    DispatchExpr,
    JumpExpr,
    DispatchAddrExpr,
    AsmExpr,
    PtrOffsetExpr,
    IntrinsicExpr,
    ZoneExpr,
    ZoneOpExpr,
    ContractPredExpr,
    ProofAssertExpr,
    ForallExpr>;

struct Expr {
    ExprVariant node;
    TypeId type = TypeRegistry::kError;
    Span span;
};

enum class DropElision : uint8_t {
    Dynamic = 0, // Runtime drop flag needed
    AlwaysLive,  // Statically live at all exits: drop unconditionally, elide flag
    AlwaysMoved, // Statically moved before all exits: skip drop completely
};

struct LocalDecl {
    LocalId id = kInvalidLocalId;
    std::string name;
    TypeId type = TypeRegistry::kError;
    bool isMutable = false;
    bool isParam = false;
    uint32_t paramIndex = 0;
    Span span;
    DropElision dropElision = DropElision::Dynamic;
    ZoneId boundZoneId = kInvalidZoneId;
    bool isManualNoAlias = false;
};

enum class MemoryEffectKind : uint8_t {
    Pure = 0,        // No visible memory reads/writes, no FFI/asm/traps
    ReadOnly,        // Reads memory only, no writes, no FFI/asm
    ArgMemRead,      // Reads only through pointer/slice arguments
    ArgMemReadWrite, // Reads/writes only through pointer/slice arguments
    GlobalEffect,    // Touches mutable globals, extern FFI, or inline asm
};

struct ParamMemorySummary {
    bool isPointerOrSlice = false;
    bool reads = false;
    bool writes = false;
    bool captured = false;
    bool returned = false;
    bool usesPtrOffset = false; // True iff param-derived ptr is offset via PtrOffsetExpr / extern
    bool noAliasProven = false;
    bool disjointProven = false; // True iff all call sites pass proved-disjoint ptr/slice args
};

struct FnMemorySummary {
    FnId fnId = kInvalidFnId;
    MemoryEffectKind effect = MemoryEffectKind::GlobalEffect;
    bool canTrap = true;
    bool isAddressTaken = false;
    bool hasLoop = false;
    bool usesZoneOnly = false;
    uint32_t zoneCount = 0;
    std::vector<ParamMemorySummary> params;
    std::vector<LoopParallelCert> loops;
};

struct Function {
    FnId id = kInvalidFnId;
    bool isExtern = false;
    bool isConst = false;
    bool hasBody = false;
    bool isVariadic = false;
    bool isInternal = false;
    // Direct C header import metadata (populated by libclang importer):
    bool isCImport = false;
    bool isCStaticInline = false;
    bool cAttrConst = false;    // GNU __attribute__((const)) — no memory reads/writes
    bool cAttrPure = false;     // GNU __attribute__((pure))  — read-only memory
    bool cAttrNoReturn = false; // _Noreturn / __attribute__((noreturn))
    std::vector<bool> cParamNonNull;      // GNU __attribute__((nonnull(...))) / _Nonnull
    std::vector<bool> cParamIsVoidPtr;    // True if original C param was `void*` / `const void*`
    std::vector<std::string> cParamNames; // Original C parameter names for diagnostics
    std::string cHeaderPath;    // Source C header for static-inline LLVM bitcode bridge
    CallingConv callingConv = CallingConv::Stag;
    std::string name;
    std::string irName;
    std::vector<TypeId> paramTypes;
    std::vector<bool> paramNoAlias;
    TypeId returnType = TypeRegistry::kUnit;
    std::vector<LocalDecl> locals;
    ExprPtr body;
    FnHints hints;
    std::vector<ExprPtr> requiresContracts; // @requires(bool_expr)
    std::vector<ExprPtr> ensuresContracts;  // @ensures(bool_expr) referencing `result`
    LocalId ensuresResultLocal = kInvalidLocalId;
    Span span;
};

struct ExternGlobal {
    GlobalId id = kInvalidGlobalId;
    bool isExtern = true;
    bool isInternal = false;
    std::string name;
    std::string irName;
    TypeId type = TypeRegistry::kError;
    bool isMutable = false;
    std::optional<ConstValue> init; // Populated for native Stag `static` / `static var` globals
    Span span;
};

struct TestEntry {
    std::string name;
    FnId fnId = kInvalidFnId;
    Span span;
};

struct HintReportEntry {
    std::string fnName;
    std::string target; // "func", "loop #N", "branch"
    std::string hint;   // e.g. "@inline", "@vectorize", "@unroll(4)", "@likely"
    HintSource source = HintSource::Auto;
    std::string detail;
};

enum class Z3ObligationKind : uint8_t {
    RegionEscape = 0,
    ZoneLifetime,
    NullDeref,
    IndexBounds,
    SliceBounds,
    PtrOffsetBounds,
    RawMemBounds,
    RawMemOverlap,
    BorrowDisjoint,
    CallArgDisjoint,
    MoveOwnership,
    DoubleDrop,
    IndexOverflow,
    IndexDivZero,
    LoopInvariant,
    CalleePrecondition,
    Postcondition,
    Termination,
    LoopCarriedIndep,
};

enum class Z3ObligationVerdict : uint8_t {
    Proved = 0,
    CachedProved,
    Disproved,
    Unknown,
};

struct Z3ObligationRecord {
    std::string fnName;
    Z3ObligationKind kind = Z3ObligationKind::IndexBounds;
    std::string description;
    Span span;
    Z3ObligationVerdict verdict = Z3ObligationVerdict::Proved;
    std::string counterexample;
    std::string smtScript;
    double solveMs = 0.0;
    bool wasSplit = false;
};

struct Z3LoopReportRecord {
    std::string fnName;
    LoopId loopId = kInvalidLoopId;
    bool terminationProved = false;
    std::string rankingDesc;
    bool dataRaceChecked = false;
    bool dataRaceFree = false;
    std::string raceWitness;
};

struct Z3VerificationReport {
    bool active = false;
    std::string z3Executable;
    std::string z3Version;
    uint64_t totalVcs = 0;
    uint64_t provedVcs = 0;
    uint64_t cachedVcs = 0;
    uint64_t splitVcs = 0;
    uint64_t disprovedVcs = 0;
    uint64_t unknownVcs = 0;
    uint64_t trustedBoundaries = 0;
    double totalSolveMs = 0.0;
    std::vector<Z3ObligationRecord> obligations;
    std::vector<Z3LoopReportRecord> loops;
    std::vector<std::string> trustedLocations;
    std::vector<FnId> szsmFallbackFnIds;
    std::vector<std::string> szsmFallbackFunctions; // "fn_name: reason"
};

struct CInlineFnSpec {
    std::string cName;
    std::string linkSymbol;
    std::string cReturnSpelling;
    std::vector<std::string> cParamSpellings;
    std::string customBody; // Optional custom C body (e.g. `return stdout;`)
    bool cReturnIsVoid = false;
    bool attrAlwaysInline = false;
};

struct CInlineUnit {
    std::string headerPath;
    bool isSystemHeader = false;
    std::string resolvedDiskPath;
    std::string headerContent; // Non-empty for virtual headers
    std::vector<std::pair<std::string, std::string>> virtualSiblings;
    std::vector<std::string> clangArgs;
    std::string unitHash;
    std::vector<CInlineFnSpec> functions;
};

struct ExportedConst {
    std::string name;
    TypeId type = TypeRegistry::kError;
    ConstValue value;
    Span span;
};

struct Program {
    TypeRegistry types;
    std::vector<ExternGlobal> externGlobals;
    std::vector<Function> functions;
    std::vector<CInlineUnit> cInlineUnits;
    std::vector<TestEntry> tests;
    std::vector<FnId> rootExportedFns;
    std::vector<GlobalId> rootExportedStatics;
    std::vector<RecordId> rootExportedRecords;
    std::vector<ChoiceId> rootExportedChoices;
    std::vector<ExportedConst> exportedConsts;
    std::unordered_map<TypeId, FnId> dropImplFns; // Concrete TypeId -> Drop::drop FnId
    std::vector<FnMemorySummary> fnMemorySummaries;
    std::vector<HintReportEntry> hintReport;
    Z3VerificationReport z3Report;
    ParMode activeParMode = ParMode::Off;
    uint64_t calibratedDispatchNs = 0;
    FnId mainFn = kInvalidFnId;

    [[nodiscard]] bool needsDrop(TypeId tid, uint32_t depth = 0) const noexcept;
};

void dumpHir(const Program &program, std::ostream &os);

} // namespace stag::hir
