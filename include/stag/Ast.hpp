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

#include "stag/SourceManager.hpp"
#include "stag/Token.hpp"
#include "stag/Type.hpp"

#include <cstdint>
#include <memory>
#include <optional>
#include <ostream>
#include <string>
#include <variant>
#include <vector>

namespace stag::ast {

enum class UnaryOp : uint8_t {
    Neg,    // -
    Pos,    // +
    Not,    // !
    BitNot, // ~
};

enum class BinaryOp : uint8_t {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    LogAnd,
    LogOr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
};

enum class AssignOp : uint8_t {
    Assign,
    AddAssign,
    SubAssign,
    MulAssign,
    DivAssign,
    RemAssign,
    BitAndAssign,
    BitOrAssign,
    BitXorAssign,
    ShlAssign,
    ShrAssign,
};

struct TypeExpr;
using TypeExprPtr = std::unique_ptr<TypeExpr>;
struct Expr;
using ExprPtr = std::unique_ptr<Expr>;

struct TraitRef {
    std::optional<std::string> moduleAlias;
    std::string name;
    Span span;
};

struct GenericParam {
    std::string name;
    Span span;
    std::vector<TraitRef> bounds;
};

struct NamedTypeExpr {
    std::optional<std::string> moduleAlias;
    std::string name;
    std::vector<TypeExprPtr> typeArgs;
};

struct PtrTypeExpr {
    bool isMutable = false; // false = ^T, true = *mut T
    TypeExprPtr pointee;
};

struct SliceTypeExpr {
    bool isMutable = false; // false = []T, true = []mut T
    TypeExprPtr element;
};

struct ArrayTypeExpr {
    ExprPtr lengthExpr;
    Span lengthSpan;
    TypeExprPtr element;
};

struct VectorTypeExpr {
    ExprPtr lengthExpr;
    Span lengthSpan;
    TypeExprPtr element;
};

struct FnPtrTypeExpr {
    bool isExtern = false;
    bool isVariadic = false;
    CallingConv callingConv = CallingConv::Stag;
    std::vector<TypeExprPtr> paramTypes;
    TypeExprPtr returnType; // optional => unit
};

struct TupleTypeExpr {
    std::vector<TypeExprPtr> elements;
};

struct ErrorUnionTypeExpr {
    std::vector<TypeExprPtr> members;
};

struct TypeExpr {
    std::variant<NamedTypeExpr, PtrTypeExpr, SliceTypeExpr, ArrayTypeExpr, VectorTypeExpr,
                 FnPtrTypeExpr, TupleTypeExpr, ErrorUnionTypeExpr>
        node;
    Span span;
};

struct Stmt;
struct BlockExpr;

using StmtPtr = std::unique_ptr<Stmt>;

struct IntLitExpr {
    uint64_t value = 0;
    LiteralSuffix suffix = LiteralSuffix::None;
};

struct FloatLitExpr {
    double value = 0.0;
    LiteralSuffix suffix = LiteralSuffix::None;
};

struct BoolLitExpr {
    bool value = false;
};

struct UnitLitExpr {};

struct NullLitExpr {};

struct StringLitExpr {
    std::string value;
};

struct FStringPart {
    bool isExpr = false;
    std::string literal;
    ExprPtr expr;
    Span span;
};

struct FStringExpr {
    std::vector<FStringPart> parts;
};

struct IdentExpr {
    std::string name;
};

struct PathExpr {
    std::vector<std::string> segments;
    std::vector<Span> segmentSpans;
    std::vector<std::vector<TypeExprPtr>> segmentTypeArgs;
};

struct UnaryExpr {
    UnaryOp op = UnaryOp::Neg;
    ExprPtr operand;
};

struct AddrOfExpr {
    bool isMutable = false; // false = &x, true = &mut x
    ExprPtr operand;
};

struct DerefExpr {
    ExprPtr operand; // expr.^
};

struct TryExpr {
    ExprPtr operand; // expr?
};

// Short-circuit coalescing: `expr ?? fallback` (for Maybe[T] / Outcome[T, E])
struct CoalesceExpr {
    ExprPtr lhs;
    ExprPtr rhs;
};

// Inline error / None handler: `expr or |e| { ... }`, `expr or { ... }`, `expr or return ...`
struct OrElseExpr {
    ExprPtr lhs;
    std::optional<std::string> errBindName;
    Span errBindSpan;
    ExprPtr handler;
};

// Compile-time reflective field access inside `const for f in fields_of[T]`: `obj.(f)`
struct ReflectFieldExpr {
    ExprPtr base;
    std::string fieldVarName;
    Span fieldVarSpan;
};

struct FieldAccessExpr {
    ExprPtr base;
    std::string field;
    Span fieldSpan;
};

struct MethodCallExpr {
    ExprPtr receiver;
    std::string method;
    Span methodSpan;
    std::vector<TypeExprPtr> typeArgs;
    std::vector<ExprPtr> args;
    std::vector<std::optional<std::string>> argNames;
    std::vector<Span> argNameSpans;
};

struct TupleLitExpr {
    std::vector<ExprPtr> elements;
};

struct TupleIndexExpr {
    ExprPtr base;
    uint32_t index = 0;
    Span indexSpan;
};

struct IndexExpr {
    ExprPtr base;
    ExprPtr index;
};

struct SliceExpr {
    ExprPtr base;
    ExprPtr start; // optional (null => 0)
    ExprPtr end;   // optional (null => len)
    bool inclusive = false;
};

struct RangeExpr {
    ExprPtr start;
    ExprPtr end;
    bool inclusive = false;
};

struct ClosureParam {
    bool isMutable = false;
    std::string name;
    Span nameSpan;
    TypeExprPtr type; // optional (inferred when omitted)
    Span span;
};

struct ClosureExpr {
    std::vector<ClosureParam> params;
    TypeExprPtr returnType; // optional (inferred when omitted)
    ExprPtr body;
};

struct RecordFieldInit {
    std::string name;
    Span nameSpan;
    ExprPtr value;
    Span span;
};

// Covers `Rec { ... }`, `Rec::<T> { ... }`, `mod::Rec::<T> { ... }`, `Choice::Var { ... }`, etc.
struct RecordLitExpr {
    std::vector<std::string> path;
    std::vector<Span> pathSpans;
    std::vector<std::vector<TypeExprPtr>> pathTypeArgs;
    std::vector<RecordFieldInit> fields;
};

struct ArrayLitExpr {
    std::vector<ExprPtr> elements;
};

struct ArrayRepeatExpr {
    ExprPtr value;
    ExprPtr countExpr;
    Span countSpan;
};

struct BinaryExpr {
    BinaryOp op = BinaryOp::Add;
    ExprPtr lhs;
    ExprPtr rhs;
};

struct AssignExpr {
    AssignOp op = AssignOp::Assign;
    ExprPtr target;
    ExprPtr value;
};

struct PipeExpr {
    ExprPtr lhs;
    ExprPtr rhs;
};

struct CastExpr {
    ExprPtr expr;
    TypeExprPtr targetType;
};

// Covers `fn(a)`, `fn[T](a)`, `mod.fn(a)`, `Type[T].assoc(a)`, `Choice.Var(a)`, named `f(x=1)`
struct CallExpr {
    std::vector<std::string> path;
    std::vector<Span> pathSpans;
    std::vector<std::vector<TypeExprPtr>> pathTypeArgs;
    std::vector<ExprPtr> args;
    std::vector<std::optional<std::string>> argNames;
    std::vector<Span> argNameSpans;
};

// Indirect call on an arbitrary function-pointer expression, e.g. `(get_cb())(1, 2)` or `arr[0](x)`.
struct IndirectCallExpr {
    ExprPtr callee;
    std::vector<ExprPtr> args;
    std::vector<std::optional<std::string>> argNames;
    std::vector<Span> argNameSpans;
};

// Compile-time `sizeof(Type)` or `alignof(Type)` yielding `i64`.
struct SizeofExpr {
    TypeExprPtr targetType;
    bool isAlignof = false;
};

struct BlockExpr {
    std::vector<StmtPtr> stmts;
    ExprPtr tail;
    bool isInlineExpr = false;
    bool isTrusted = false;
    bool isCritical = false;
    Span span;
};

struct HintAttr {
    std::string name;
    std::optional<int64_t> intArg;
    std::shared_ptr<Expr> exprArg; // For @requires(e), @ensures(e), @invariant(e), @decreases(e)
    Span span;
};

struct IfExpr {
    ExprPtr condition;
    std::unique_ptr<BlockExpr> thenBranch;
    ExprPtr elseBranch;
    std::vector<HintAttr> hints;
    bool isConst = false; // `if const cond { ... }` / `elif const cond { ... }`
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

struct FieldPatternBind {
    std::string fieldName;
    Span fieldSpan;
    std::string bindName;
    Span bindSpan;
    bool isMutable = false;
};

struct ElsePattern {};

struct IntPattern {
    uint64_t magnitude = 0;
    bool isNegative = false;
    LiteralSuffix suffix = LiteralSuffix::None;
};

struct BoolPattern {
    bool value = false;
};

struct StrPattern {
    std::string value;
};

struct ConstPattern {
    std::optional<std::string> moduleAlias;
    std::string name;
};

struct ChoicePattern {
    std::optional<std::string> moduleAlias;
    std::string choiceName;
    Span choiceSpan;
    std::vector<TypeExprPtr> typeArgs;
    std::string variantName;
    Span variantSpan;
    bool hasTupleBind = false;
    bool tupleBindMutable = false;
    bool tupleBindDeref = false; // `case Opt.Some(*v):` -> auto-deref Copy payload on pointer match
    std::string tupleBindName;
    Span tupleBindSpan;
    bool hasRecordFields = false;
    std::vector<FieldPatternBind> fields;
    bool isErrorUnionPattern = false; // `case IoErr(e): ...` matching member type of error union
};

struct MatchPattern {
    std::variant<ElsePattern, IntPattern, BoolPattern, StrPattern, ConstPattern, ChoicePattern> node;
    Span span;
};

struct MatchArm {
    MatchPattern pattern;
    ExprPtr body;
    Span span;
};

struct WhenMatchExpr {
    ExprPtr subject;
    std::vector<MatchArm> arms;
};

struct LoopExpr {
    std::optional<std::string> label;
    Span labelSpan;
    ExprPtr condition;
    std::unique_ptr<BlockExpr> body;
    std::vector<HintAttr> hints;
};

struct ForExpr {
    std::optional<std::string> label;
    Span labelSpan;
    bool isMutable = false;
    std::string varName;
    Span varSpan;
    ExprPtr iterable;
    std::unique_ptr<BlockExpr> body;
    std::vector<HintAttr> hints;
};

enum class ReflectKind : uint8_t {
    FieldsOf = 0,
    VariantsOf,
};

// Compile-time unrolled reflection loop: `const for f in fields_of[T] { ... }` / `variants_of[T]`
struct ConstForExpr {
    std::string varName;
    Span varSpan;
    ReflectKind kind = ReflectKind::FieldsOf;
    TypeExprPtr targetType;
    std::unique_ptr<BlockExpr> body;
};

struct ZoneExpr {
    std::string name;
    Span nameSpan;
    std::unique_ptr<BlockExpr> body;
};

struct BreakExpr {
    std::optional<std::string> label;
    Span labelSpan;
    ExprPtr value;
};

struct ContinueExpr {
    std::optional<std::string> label;
    Span labelSpan;
};

struct ReturnExpr {
    ExprPtr value;
    std::vector<HintAttr> hints;
};

struct DispatchArm {
    std::string label;
    Span labelSpan;
    std::unique_ptr<BlockExpr> body;
    Span span;
};

struct DispatchExpr {
    ExprPtr indexExpr;
    std::vector<std::string> targets;
    std::vector<Span> targetSpans;
    std::vector<DispatchArm> arms;
};

struct JumpExpr {
    ExprPtr target;
    bool isAddr = false; // false = indexed `jump idx`, true = raw code pointer `jump_addr(ptr)`
};

struct DispatchAddrExpr {
    std::string label;
    Span labelSpan;
};

struct AsmInput {
    std::optional<std::string> name;
    Span nameSpan;
    std::string constraint;
    Span constraintSpan;
    ExprPtr value;
    Span span;
};

struct AsmOutput {
    std::optional<std::string> name;
    Span nameSpan;
    std::string constraint;
    Span constraintSpan;
    TypeExprPtr type;
    Span span;
};

struct AsmInOut {
    std::optional<std::string> name;
    Span nameSpan;
    std::string constraint;
    Span constraintSpan;
    ExprPtr value;
    Span span;
};

struct AsmClobber {
    std::string name;
    Span span;
};

struct AsmExpr {
    std::vector<std::string> templates;
    std::vector<Span> templateSpans;
    std::vector<AsmInput> inputs;
    std::vector<AsmOutput> outputs;
    std::vector<AsmInOut> inouts;
    std::vector<AsmClobber> clobbers;
    bool isVolatile = false;
    bool isPure = false;
    bool isAlignStack = false;
    bool hasIntel = false;
    bool hasAtt = false;
    Span intelSpan;
    Span attSpan;
};

// Formal proof checkpoint `@assert(bool_expr)` (zero runtime codegen; proved by Z3).
struct ProofAssertExpr {
    ExprPtr condition;
};

// Bounded universal quantifier `forall(i in lo..hi, pred)` inside formal contracts.
struct ForallExpr {
    std::string varName;
    Span varSpan;
    ExprPtr start;
    ExprPtr end;
    bool inclusive = false;
    ExprPtr body;
};

using ExprVariant = std::variant<
    IntLitExpr,
    FloatLitExpr,
    BoolLitExpr,
    UnitLitExpr,
    NullLitExpr,
    StringLitExpr,
    FStringExpr,
    IdentExpr,
    PathExpr,
    UnaryExpr,
    AddrOfExpr,
    DerefExpr,
    TryExpr,
    CoalesceExpr,
    OrElseExpr,
    ReflectFieldExpr,
    FieldAccessExpr,
    MethodCallExpr,
    IndexExpr,
    SliceExpr,
    RangeExpr,
    ClosureExpr,
    RecordLitExpr,
    TupleLitExpr,
    TupleIndexExpr,
    ArrayLitExpr,
    ArrayRepeatExpr,
    BinaryExpr,
    AssignExpr,
    PipeExpr,
    CastExpr,
    CallExpr,
    IndirectCallExpr,
    SizeofExpr,
    std::unique_ptr<BlockExpr>,
    IfExpr,
    WhenExpr,
    WhenMatchExpr,
    LoopExpr,
    ForExpr,
    ConstForExpr,
    ZoneExpr,
    BreakExpr,
    ContinueExpr,
    ReturnExpr,
    DispatchExpr,
    JumpExpr,
    DispatchAddrExpr,
    AsmExpr,
    ProofAssertExpr,
    ForallExpr>;

struct Expr {
    ExprVariant node;
    Span span;

    [[nodiscard]] bool isBlockLike() const noexcept {
        return std::holds_alternative<std::unique_ptr<BlockExpr>>(node) ||
               std::holds_alternative<IfExpr>(node) ||
               std::holds_alternative<WhenExpr>(node) ||
               std::holds_alternative<WhenMatchExpr>(node) ||
               std::holds_alternative<LoopExpr>(node) ||
               std::holds_alternative<ForExpr>(node) ||
               std::holds_alternative<ConstForExpr>(node) ||
               std::holds_alternative<ZoneExpr>(node) ||
               std::holds_alternative<DispatchExpr>(node) ||
               std::holds_alternative<AsmExpr>(node);
    }
};

struct BindingStmt {
    bool isMutable = false;
    std::string name;
    Span nameSpan;
    TypeExprPtr typeAnn;
    ExprPtr init;
    bool hasSemicolon = false;
};

struct DestructItem {
    bool isWildcard = false;
    bool isMutable = false;
    bool isNested = false;
    std::string name;
    Span nameSpan;
    Span span;
    std::vector<DestructItem> nested; // non-empty when nested tuple pattern `((a, b), c)`
};

struct TupleDestructStmt {
    std::vector<DestructItem> items;
    TypeExprPtr typeAnn; // optional: `(x, y): (i64, i64) := expr`
    ExprPtr init;
    bool hasSemicolon = false;
};

struct ExprStmt {
    ExprPtr expr;
    bool hasSemicolon = false;
};

struct DeferStmt {
    ExprPtr condition; // optional: non-null for `defer if cond { ... }`
    ExprPtr body;
    bool hasSemicolon = false;
};

struct ErrDeferStmt {
    std::optional<std::string> errBindName;
    Span errBindSpan;
    ExprPtr body;
    bool hasSemicolon = false;
};

struct StaticAssertStmt {
    ExprPtr condition;
    std::string message;
    Span messageSpan;
    bool hasSemicolon = false;
};

using StmtVariant =
    std::variant<BindingStmt, TupleDestructStmt, ExprStmt, DeferStmt, ErrDeferStmt, StaticAssertStmt>;

struct Stmt {
    StmtVariant node;
    Span span;
};

enum class SelfKind : uint8_t {
    None = 0,
    Value,    // self
    MutValue, // var self
    Ref,      // in self
    MutRef,   // mut self
};

struct Param {
    bool isMutable = false;
    std::string name;
    Span nameSpan;
    TypeExprPtr type;
    ExprPtr defaultValue; // optional: `color: str = "red"`
    Span span;
    bool isNoAlias = false;
    Span noAliasSpan;
};

struct FnDecl {
    bool isExtern = false;
    bool isPub = false;
    bool isConst = false;
    bool isVariadic = false;
    CallingConv callingConv = CallingConv::Stag;
    SelfKind selfKind = SelfKind::None;
    Span selfSpan;
    std::string name;
    Span nameSpan;
    std::vector<GenericParam> typeParams;
    std::vector<Param> params;
    TypeExprPtr returnType;
    ExprPtr body;
    std::vector<HintAttr> hints;
    bool hasSemicolon = false;
    Span span;
};

struct RecordFieldDecl {
    std::string name;
    Span nameSpan;
    TypeExprPtr type;
    Span span;
};

struct RecordDecl {
    bool isPub = false;
    bool isExtern = false;
    bool isOpaque = false;
    bool isUnion = false;
    bool isPacked = false;
    std::string name;
    Span nameSpan;
    std::vector<GenericParam> typeParams;
    std::vector<RecordFieldDecl> fields;
    Span span;
};

struct ExternGlobalDecl {
    bool isPub = false;
    bool isMutable = false;
    std::string name;
    Span nameSpan;
    TypeExprPtr type;
    bool hasSemicolon = false;
    Span span;
};

struct StaticDecl {
    bool isPub = false;
    bool isMutable = false;
    std::string name;
    Span nameSpan;
    TypeExprPtr type;
    ExprPtr value;
    bool hasSemicolon = false;
    Span span;
};

struct ChoiceVariantDecl {
    std::string name;
    Span nameSpan;
    VariantKind kind = VariantKind::Unit;
    TypeExprPtr tuplePayloadType;
    std::vector<RecordFieldDecl> fields;
    Span span;
};

struct ChoiceDecl {
    bool isPub = false;
    std::string name;
    Span nameSpan;
    std::vector<GenericParam> typeParams;
    std::vector<ChoiceVariantDecl> variants;
    Span span;
};

struct ConstDecl {
    bool isPub = false;
    std::string name;
    Span nameSpan;
    TypeExprPtr type;
    ExprPtr value;
    bool hasSemicolon = false;
    Span span;
};

struct AssocTypeDecl {
    std::string name;
    Span nameSpan;
    TypeExprPtr defaultType;
    Span span;
};

struct TraitDecl {
    bool isPub = false;
    std::string name;
    Span nameSpan;
    std::vector<TraitRef> supertraits;
    std::vector<AssocTypeDecl> assocTypes;
    std::vector<FnDecl> methods;
    Span span;
};

struct OnDecl {
    std::string targetType;
    Span targetTypeSpan;
    std::vector<GenericParam> typeParams;
    std::optional<TraitRef> forTrait;
    std::vector<AssocTypeDecl> assocTypes;
    std::vector<FnDecl> methods;
    bool wasInline = false;
    Span span;
};

struct ImportItem {
    std::string name;
    Span span;
};

struct ImportDecl {
    std::vector<std::string> path;
    bool isCImport = false;
    bool cIsSystemHeader = false;
    std::string cHeaderPath;
    std::optional<std::string> alias;
    Span aliasSpan;
    std::vector<ImportItem> items;
    bool hasSemicolon = false;
    Span span;
};

struct TestDecl {
    std::string name;
    Span nameSpan;
    std::unique_ptr<BlockExpr> body;
    Span span;
};

struct StaticAssertDecl {
    ExprPtr condition;
    std::string message;
    Span messageSpan;
    bool hasSemicolon = false;
    Span span;
};

struct Program {
    std::vector<ImportDecl> imports;
    std::vector<ConstDecl> constants;
    std::vector<StaticDecl> statics;
    std::vector<ExternGlobalDecl> externGlobals;
    std::vector<RecordDecl> records;
    std::vector<ChoiceDecl> choices;
    std::vector<TraitDecl> traits;
    std::vector<OnDecl> onBlocks;
    std::vector<FnDecl> functions;
    std::vector<TestDecl> tests;
    std::vector<StaticAssertDecl> staticAsserts;
    bool usesFString = false;
};

[[nodiscard]] std::string_view unaryOpName(UnaryOp op) noexcept;
[[nodiscard]] std::string_view binaryOpName(BinaryOp op) noexcept;
[[nodiscard]] std::string_view assignOpName(AssignOp op) noexcept;
[[nodiscard]] std::string formatTypeExpr(const TypeExpr &ty);

void dumpAst(const Program &program, std::ostream &os);

} // namespace stag::ast
