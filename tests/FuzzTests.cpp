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

#include "TestFramework.hpp"
#include "stag/Backend.hpp"
#include "stag/Driver.hpp"
#include "stag/Formatter.hpp"
#include "stag/Lexer.hpp"
#include "stag/Parser.hpp"
#include "stag/Type.hpp"
#include "stag/Z3MemoryVerifier.hpp"
#include "../tools/fuzzer/stag_fuzz_synth.hpp"

#include <llvm/IR/LLVMContext.h>

#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <iostream>
#include <random>
#include <sstream>
#include <string>
#include <vector>

using namespace stag;

namespace {

int fuzzScale() {
    if (const char *env = std::getenv("STAG_FUZZ_SCALE")) {
        const int v = std::atoi(env);
        if (v >= 1 && v <= 20) return v;
    }
    return 1;
}

bool hasInternalCompilerError(const DiagnosticEngine &diags) {
    for (const auto &d : diags.diagnostics()) {
        if (d.code == "E9001" || d.code == "E9002") {
            return true;
        }
    }
    return false;
}

// Runs the full pipeline + Formatter on arbitrary source text.
// Invariant: NEVER crashes, NEVER hits E9001/E9002 (LLVM IR verification failure) at O0 or O2.
bool checkArbitraryInputSoundness(const std::string &src, std::string &failureDetail) {
    {
        DiagnosticEngine fmtDiags;
        const FormatResult fr = formatSource(src, "<fuzz_fmt>", fmtDiags);
        (void)fr;
    }
    Driver driver;
    for (OptLevel opt : {OptLevel::O0, OptLevel::O2}) {
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::LlvmIr;
        opts.optLevel = opt;
        opts.verifyOnly = true;

        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        (void)driver.compileBuffer("<fuzz>", src, opts, ctx, sm, diags);
        if (hasInternalCompilerError(diags)) {
            failureDetail = diags.renderToString(sm, false);
            return false;
        }
    }
    return true;
}

bool checkFormatIdempotentAndAstEqual(const std::string &src, std::string &outFormatted,
                                      std::string &errOut) {
    DiagnosticEngine d1;
    const FormatResult r1 = formatSource(src, "<fuzz_fmt1>", d1);
    if (!r1.success || d1.hasErrors()) {
        errOut = "formatSource pass 1 failed";
        return false;
    }
    DiagnosticEngine d2;
    const FormatResult r2 = formatSource(r1.formatted, "<fuzz_fmt2>", d2);
    if (!r2.success || d2.hasErrors() || r2.formatted != r1.formatted) {
        errOut = "formatSource idempotency failed";
        return false;
    }
    // Verify AST invariance: formatting must NEVER alter the parsed AST!
    SourceManager smA, smB;
    DiagnosticEngine da, db;
    const FileId fa = smA.addBuffer("<a.stag>", src);
    const FileId fb = smB.addBuffer("<b.stag>", r1.formatted);
    auto toksA = Lexer(fa, smA.getFile(fa)->content, da).tokenize();
    auto toksB = Lexer(fb, smB.getFile(fb)->content, db).tokenize();
    auto astA = Parser(toksA, da, 0, true).parseProgram();
    auto astB = Parser(toksB, db).parseProgram();
    if (da.hasErrors() || db.hasErrors()) {
        errOut = "AST verification parse failed";
        return false;
    }
    std::ostringstream sa, sb;
    ast::dumpAst(astA, sa);
    ast::dumpAst(astB, sb);
    if (sa.str() != sb.str()) {
        errOut = "formatter changed AST!";
        return false;
    }
    outFormatted = r1.formatted;
    return true;
}

// Type-aware grammar-directed generator producing guaranteed type-valid Stag programs
// covering primitives, records (including zero-sized & self-referential via pointers),
// fixed-size arrays, typed pointers (`^T`, `^stag T`, `null`, `&`, `&stag`, `.^`),
// control flow, divergence, pipes, casts, and target-valid inline asm.
class ValidProgramGenerator {
public:
    explicit ValidProgramGenerator(uint64_t seed) : rng_(seed) {}

    std::string generateProgram() {
        std::ostringstream out;
        tr_ = TypeRegistry{};
        helpers_.clear();
        labelCounter_ = 0;

        // Register 3 records: PairRec (non-empty), EmptyRec (zero-sized), NodeRec (self-ptr).
        pairRecId_ = tr_.registerRecord("PairRec", Span{});
        tr_.setRecordFields(pairRecId_, {
            RecordFieldInfo{"a", TypeRegistry::kI64, Span{}},
            RecordFieldInfo{"b", TypeRegistry::kI32, Span{}},
        });
        pairRecTy_ = tr_.getRecord(pairRecId_).typeId;

        emptyRecId_ = tr_.registerRecord("EmptyRec", Span{});
        tr_.setRecordFields(emptyRecId_, {});
        emptyRecTy_ = tr_.getRecord(emptyRecId_).typeId;

        nodeRecId_ = tr_.registerRecord("NodeRec", Span{});
        nodeRecTy_ = tr_.getRecord(nodeRecId_).typeId;
        const TypeId nodePtrTy = tr_.getPointer(nodeRecTy_, false);
        tr_.setRecordFields(nodeRecId_, {
            RecordFieldInfo{"val", TypeRegistry::kI64, Span{}},
            RecordFieldInfo{"next", nodePtrTy, Span{}},
        });

        tagChoiceId_ = tr_.registerChoice("TagChoice", Span{});
        tr_.setChoiceVariants(tagChoiceId_, {
            ChoiceVariantInfo{"A", VariantKind::Unit, 0, {}, Span{}, true},
            ChoiceVariantInfo{"B", VariantKind::Unit, 0, {}, Span{}, true},
            ChoiceVariantInfo{"C", VariantKind::Unit, 0, {}, Span{}, true},
        });
        tagChoiceTy_ = tr_.getChoice(tagChoiceId_).typeId;

        dataChoiceId_ = tr_.registerChoice("DataChoice", Span{});
        tr_.setChoiceVariants(dataChoiceId_, {
            ChoiceVariantInfo{"None", VariantKind::Unit, 0, {}, Span{}, true},
            ChoiceVariantInfo{"Num", VariantKind::Tuple, TypeRegistry::kI64, {}, Span{}, false},
            ChoiceVariantInfo{"Named", VariantKind::Record, 0,
                              {RecordFieldInfo{"x", TypeRegistry::kI64, Span{}},
                               RecordFieldInfo{"s", TypeRegistry::kStr, Span{}}},
                              Span{}, false},
        });
        dataChoiceTy_ = tr_.getChoice(dataChoiceId_).typeId;

        tr_.computeAggregateLayoutFlags();

        arr4I64Ty_ = tr_.getArray(TypeRegistry::kI64, 4);
        sliceI64Ty_ = tr_.getSlice(TypeRegistry::kI64, false);
        ptrI64Ty_ = tr_.getPointer(TypeRegistry::kI64, false);
        ptrMutI64Ty_ = tr_.getPointer(TypeRegistry::kI64, true);
        fnI64Ty_ = tr_.getFnPtr({TypeRegistry::kI64}, TypeRegistry::kI64, false, false);

        out << "const func cf_len() -> i64:\n"
               "    var s: i64 = 0\n"
               "    var i: i64 = 1\n"
               "    while i <= 2:\n"
               "        s += i\n"
               "        i += 1\n"
               "    s + 1\n\n";
        out << "const ARR_LEN: i64 = cf_len()\n";
        out << "const KEY_NUM: i64 = 7\n";
        out << "const TAG_STR: str = \"stag\"\n\n";
        out << "trait FuzzScore:\n"
               "    func fscore(in self) -> i64\n"
               "    func fscore2(in self) -> i64 = self.fscore() + 1\n\n";
        out << "attach i64 : FuzzScore:\n"
               "    func fscore(in self) -> i64 = *self\n\n";
        out << "func eval_score[T: FuzzScore](v: T) -> i64 = v.fscore2()\n\n";
        out << "record GWrap[T]:\n    val: T\n\n";
        out << "choice GOpt[T]:\n    None\n    Some(T)\n\n"
               "    pub func or_val(in self, fb: T) -> T:\n"
               "        match *self:\n"
               "            case GOpt.Some(v): v\n"
               "            case GOpt.None: fb\n\n";
        out << "func gid[T](x: T) -> T = x\n\n";
        out << "static G_RO: i64 = cf_len() + 3\n";
        out << "static var G_RW: i64 = 10\n";
        out << "static G_OPT_STR: GOpt[str] = GOpt.Some(\"ok\")\n\n";
        out << "extern record CFuzz16:\n    a: i64\n    b: f64\n\n";
        out << "extern record CFuzzOpaque\n\n";
        out << "extern packed record CFuzzP9:\n    tag: u8\n    val: i64\n\n";
        out << "extern union CFuzzU8:\n    i: i64\n    d: f64\n\n";
        out << "extern func cfuzz_echo(v: CFuzz16) -> CFuzz16 = v\n";
        out << "extern func cfuzz_p9(v: CFuzzP9) -> CFuzzP9 = v\n";
        out << "extern func cfuzz_u8(v: CFuzzU8) -> CFuzzU8 = v\n\n";
        out << "const CFUZZ_SZ: i64 = sizeof(CFuzz16) + alignof(CFuzz16) + sizeof(CFuzzP9) + sizeof(CFuzzU8)\n\n";
        out << "func fp_inc(x: i64) -> i64 = x + 1\n";
        out << "func fp_dbl(x: i64) -> i64 = x * 2\n\n";
        out << "record PairRec:\n"
               "    a: i64\n"
               "    b: i32\n\n"
               "    pub func make(a: i64, b: i32) -> PairRec = PairRec { a: a, b: b }\n"
               "    pub func sum(in self) -> i64 = self.a + self.b as i64\n"
               "    pub func bump(mut self, d: i64):\n"
               "        self.a += d\n\n";
        out << "record EmptyRec\n\n";
        out << "record NodeRec:\n    val: i64\n    next: *NodeRec\n\n";
        out << "choice TagChoice:\n    A\n    B\n    C\n\n";
        out << "choice DataChoice:\n"
               "    None\n"
               "    Num(i64)\n"
               "    Named { x: i64, s: str }\n\n"
               "    pub func tag_score(in self) -> i64:\n"
               "        match *self:\n"
               "            case DataChoice.None: 0\n"
               "            case DataChoice.Num(v): v\n"
               "            case DataChoice.Named { x, s }: x + s.len\n\n";

        const int numHelpers = pickInt(2, 4);
        for (int i = 0; i < numHelpers; ++i) {
            HelperSig h;
            h.name = "helper_" + std::to_string(i);
            const int nParams = pickInt(1, 3);
            bool hasPtrParam = false;
            for (int p = 0; p < nParams; ++p) {
                TypeId pt = pickAnyType();
                while (hasPtrParam &&
                       (pt == ptrI64Ty_ || pt == ptrMutI64Ty_ || pt == sliceI64Ty_)) {
                    pt = pickAnyType();
                }
                if (pt == ptrI64Ty_ || pt == ptrMutI64Ty_ || pt == sliceI64Ty_) {
                    hasPtrParam = true;
                }
                h.paramTypes.push_back(pt);
            }
            h.retType = pickAnyType();
            // Do not generate helper functions returning raw pointers/slices to local stack slots
            // (which SZSM E4001 statically rejects as dangling stack escapes).
            while (h.retType == ptrI64Ty_ || h.retType == ptrMutI64Ty_ || h.retType == sliceI64Ty_) {
                h.retType = pickAnyType();
            }
            helpers_.push_back(h);
        }

        for (size_t i = 0; i < helpers_.size(); ++i) {
            emitHelperFn(out, helpers_[i]);
        }

        out << "func main() -> i32:\n";
        std::vector<VarInfo> vars;
        std::vector<LoopInfo> loops;
        emitStatements(out, vars, loops, TypeRegistry::kI32, 0, pickInt(3, 6), 1);
        out << "    ";
        emitExpr(out, TypeRegistry::kI32, vars, loops, TypeRegistry::kI32, 1);
        out << "\n";
        return out.str();
    }

private:
    struct VarInfo {
        std::string name;
        TypeId type;
        bool isMutable;
    };

    struct LoopInfo {
        std::string label;
        bool isWhile;
        TypeId breakType;
    };

    struct HelperSig {
        std::string name;
        std::vector<TypeId> paramTypes;
        TypeId retType;
    };

    int pickInt(int lo, int hi) {
        std::uniform_int_distribution<int> dist(lo, hi);
        return dist(rng_);
    }

    bool chance(int percent) { return pickInt(1, 100) <= percent; }

    TypeId pickNumericType() {
        static constexpr TypeId kTypes[] = {
            TypeRegistry::kI8,  TypeRegistry::kI16, TypeRegistry::kI32, TypeRegistry::kI64,
            TypeRegistry::kU8,  TypeRegistry::kU16, TypeRegistry::kU32, TypeRegistry::kU64,
            TypeRegistry::kF32, TypeRegistry::kF64,
        };
        return kTypes[static_cast<size_t>(pickInt(0, 9))];
    }

    static std::string ind(int level) { return std::string(static_cast<size_t>(level * 4), ' '); }

    TypeId pickAnyType() {
        const int r = pickInt(0, 21);
        switch (r) {
        case 0: return TypeRegistry::kI8;
        case 1: return TypeRegistry::kI16;
        case 2: return TypeRegistry::kI32;
        case 3: return TypeRegistry::kI64;
        case 4: return TypeRegistry::kU8;
        case 5: return TypeRegistry::kU16;
        case 6: return TypeRegistry::kU32;
        case 7: return TypeRegistry::kU64;
        case 8: return TypeRegistry::kF32;
        case 9: return TypeRegistry::kF64;
        case 10: return TypeRegistry::kBool;
        case 11: return TypeRegistry::kUnit;
        case 12: return TypeRegistry::kStr;
        case 13: return pairRecTy_;
        case 14: return emptyRecTy_;
        case 15: return arr4I64Ty_;
        case 16: return sliceI64Ty_;
        case 17: return ptrI64Ty_;
        case 18: return ptrMutI64Ty_;
        case 19: return tagChoiceTy_;
        case 20: return dataChoiceTy_;
        default: return fnI64Ty_;
        }
    }

    void emitHelperFn(std::ostringstream &out, const HelperSig &sig) {
        out << "func " << sig.name << "(";
        std::vector<VarInfo> vars;
        for (size_t i = 0; i < sig.paramTypes.size(); ++i) {
            if (i > 0) out << ", ";
            const bool isMut = chance(45);
            const std::string pName = "p" + std::to_string(i);
            if (isMut) out << "var ";
            out << pName << ": " << tr_.format(sig.paramTypes[i]);
            vars.push_back(VarInfo{pName, sig.paramTypes[i], isMut});
        }
        out << ") -> " << tr_.format(sig.retType) << ":\n";
        std::vector<LoopInfo> loops;
        emitStatements(out, vars, loops, sig.retType, 0, pickInt(1, 4), 1);
        out << "    ";
        emitExpr(out, sig.retType, vars, loops, sig.retType, 1);
        out << "\n\n";
    }

    void emitLiteral(std::ostringstream &out, TypeId ty) {
        if (ty == pairRecTy_) {
            out << "PairRec { a: " << pickInt(-100, 100) << "i64, b: " << pickInt(-100, 100)
                << "i32 }";
            return;
        }
        if (ty == emptyRecTy_) {
            out << "EmptyRec {}";
            return;
        }
        if (ty == nodeRecTy_) {
            out << "NodeRec { val: " << pickInt(-100, 100) << "i64, next: null }";
            return;
        }
        if (ty == fnI64Ty_) {
            const int f = pickInt(0, 2);
            if (f == 0) out << "fp_inc";
            else if (f == 1) out << "fp_dbl";
            else out << "(null as func(i64) -> i64)";
            return;
        }
        if (ty == arr4I64Ty_) {
            if (chance(50)) {
                out << "[" << pickInt(-50, 50) << "i64; ARR_LEN]";
            } else {
                out << "[" << pickInt(-50, 50) << "i64, " << pickInt(-50, 50) << "i64, "
                    << pickInt(-50, 50) << "i64, " << pickInt(-50, 50) << "i64]";
            }
            return;
        }
        if (ty == sliceI64Ty_) {
            out << "(do: _sa: [ARR_LEN]i64 := [1, 2, 3, 4]; _sa[0..2])";
            return;
        }
        if (ty == tagChoiceTy_) {
            static constexpr const char *kTags[] = {"TagChoice.A", "TagChoice.B", "TagChoice.C"};
            out << kTags[static_cast<size_t>(pickInt(0, 2))];
            return;
        }
        if (ty == dataChoiceTy_) {
            const int v = pickInt(0, 2);
            if (v == 0) {
                out << "DataChoice.None";
            } else if (v == 1) {
                out << "DataChoice.Num(" << pickInt(-50, 50) << "i64)";
            } else {
                out << "(DataChoice.Named { x: " << pickInt(-50, 50) << "i64, s: TAG_STR })";
            }
            return;
        }
        if (ty == TypeRegistry::kStr) {
            static constexpr const char *kStrs[] = {"\"\"", "\"a\"", "\"stag\"", "TAG_STR"};
            out << kStrs[static_cast<size_t>(pickInt(0, 3))];
            return;
        }
        if (tr_.isPointer(ty)) {
            out << "(null as " << tr_.format(ty) << ")";
            return;
        }

        switch (ty) {
        case TypeRegistry::kI8: out << pickInt(-128, 127) << "i8"; break;
        case TypeRegistry::kI16: out << pickInt(-1000, 1000) << "i16"; break;
        case TypeRegistry::kI32: out << pickInt(-10000, 10000) << "i32"; break;
        case TypeRegistry::kI64: out << pickInt(-10000, 10000) << "i64"; break;
        case TypeRegistry::kU8: out << pickInt(0, 255) << "u8"; break;
        case TypeRegistry::kU16: out << pickInt(0, 1000) << "u16"; break;
        case TypeRegistry::kU32: out << pickInt(0, 10000) << "u32"; break;
        case TypeRegistry::kU64: out << pickInt(0, 10000) << "u64"; break;
        case TypeRegistry::kF32: out << pickInt(1, 50) << ".25f32"; break;
        case TypeRegistry::kF64: out << pickInt(1, 50) << ".5f64"; break;
        case TypeRegistry::kBool: out << (chance(50) ? "true" : "false"); break;
        case TypeRegistry::kUnit: out << "()"; break;
        default: out << "0i64"; break;
        }
    }

    void emitStatements(std::ostringstream &out, std::vector<VarInfo> &vars,
                        const std::vector<LoopInfo> &loops, TypeId fnRet, int depth, int count,
                        int indent) {
        for (int i = 0; i < count; ++i) {
            out << ind(indent);
            const int choice = pickInt(0, 7);
            if (choice == 7) {
                std::vector<VarInfo> muts;
                for (const auto &v : vars) {
                    if (v.isMutable && (v.type == TypeRegistry::kI64 || v.type == pairRecTy_)) {
                        muts.push_back(v);
                    }
                }
                const bool guarded = chance(50);
                if (guarded) {
                    out << "defer if " << (chance(50) ? "true" : "false") << ":\n";
                } else {
                    out << "defer:\n";
                }
                out << ind(indent + 1);
                if (!muts.empty()) {
                    const VarInfo &t =
                        muts[static_cast<size_t>(pickInt(0, static_cast<int>(muts.size()) - 1))];
                    if (t.type == pairRecTy_) {
                        out << t.name << ".bump(1)\n";
                    } else {
                        out << t.name << " += 1\n";
                    }
                } else {
                    out << "_d := PairRec.make(1, 2).sum()\n";
                }
            } else if (choice <= 1) {
                const bool isMut = chance(55);
                const TypeId ty = pickAnyType();
                const std::string vName =
                    "v_" + std::to_string(depth) + "_" + std::to_string(varCounter_++);
                if (isMut) {
                    out << "var " << vName << ": " << tr_.format(ty) << " = ";
                } else {
                    out << vName << ": " << tr_.format(ty) << " := ";
                }
                emitExpr(out, ty, vars, loops, fnRet, depth + 1);
                out << "\n";
                vars.push_back(VarInfo{vName, ty, isMut});
            } else if (choice == 2) {
                std::vector<VarInfo> muts;
                for (const auto &v : vars) {
                    if (v.isMutable) muts.push_back(v);
                }
                if (!muts.empty()) {
                    const VarInfo &target =
                        muts[static_cast<size_t>(pickInt(0, static_cast<int>(muts.size()) - 1))];
                    if (target.type == pairRecTy_ && chance(60)) {
                        if (chance(50)) {
                            out << target.name << ".a += ";
                            emitExpr(out, TypeRegistry::kI64, vars, loops, fnRet, depth + 1);
                        } else {
                            out << target.name << ".b = ";
                            emitExpr(out, TypeRegistry::kI32, vars, loops, fnRet, depth + 1);
                        }
                        out << "\n";
                    } else if (target.type == arr4I64Ty_ && chance(60)) {
                        out << target.name << "[" << pickInt(0, 3) << "] += ";
                        emitExpr(out, TypeRegistry::kI64, vars, loops, fnRet, depth + 1);
                        out << "\n";
                    } else if (tr_.isConcreteInt(target.type) && chance(50)) {
                        static constexpr const char *kOps[] = {"+=", "-=", "*=", "&=",
                                                               "|=", "^=", "<<=", ">>="};
                        out << target.name << " " << kOps[static_cast<size_t>(pickInt(0, 7))]
                            << " ";
                        emitExpr(out, target.type, vars, loops, fnRet, depth + 1);
                        out << "\n";
                    } else {
                        out << target.name << " = ";
                        emitExpr(out, target.type, vars, loops, fnRet, depth + 1);
                        out << "\n";
                    }
                } else {
                    out << "pass\n";
                }
            } else if (choice == 3 && depth < 3) {
                out << "if ";
                emitExpr(out, TypeRegistry::kBool, vars, loops, fnRet, depth + 1);
                out << ":\n";
                auto innerVars = vars;
                emitStatements(out, innerVars, loops, fnRet, depth + 1, 1, indent + 1);
                if (chance(25)) {
                    out << ind(indent + 1) << "return ";
                    emitExpr(out, fnRet, innerVars, loops, fnRet, depth + 2);
                    out << "\n";
                } else if (!loops.empty() && chance(30)) {
                    const auto &lp =
                        loops[static_cast<size_t>(pickInt(0, static_cast<int>(loops.size()) - 1))];
                    if (chance(50)) {
                        out << ind(indent + 1) << "continue @" << lp.label << "\n";
                    } else if (lp.isWhile) {
                        out << ind(indent + 1) << "break @" << lp.label << "\n";
                    } else {
                        out << ind(indent + 1) << "break @" << lp.label << " ";
                        emitExpr(out, lp.breakType, innerVars, loops, fnRet, depth + 2);
                        out << "\n";
                    }
                }
            } else if (choice == 4 && depth < 2) {
                const std::string lbl = "lw" + std::to_string(labelCounter_++);
                out << "@" << lbl << ": while ";
                emitExpr(out, TypeRegistry::kBool, vars, loops, fnRet, depth + 1);
                out << ":\n";
                auto innerLoops = loops;
                innerLoops.push_back(LoopInfo{lbl, true, TypeRegistry::kUnit});
                auto innerVars = vars;
                emitStatements(out, innerVars, innerLoops, fnRet, depth + 1, 1, indent + 1);
                out << ind(indent + 1) << "break @" << lbl << "\n";
            } else if (choice == 5) {
                std::vector<std::string> mutPtrs;
                for (const auto &v : vars) {
                    if (v.type == ptrMutI64Ty_) mutPtrs.push_back(v.name);
                }
                if (!mutPtrs.empty()) {
                    const auto &pName =
                        mutPtrs[static_cast<size_t>(pickInt(0, static_cast<int>(mutPtrs.size()) - 1))];
                    out << "if " << pName << " != null:\n" << ind(indent + 1) << "*" << pName << " = ";
                    emitExpr(out, TypeRegistry::kI64, vars, loops, fnRet, depth + 2);
                    out << "\n";
                } else {
                    out << "asm volatile { \"nop\" }\n";
                }
            } else {
                out << "match:\n" << ind(indent + 1) << "case ";
                emitExpr(out, TypeRegistry::kBool, vars, loops, fnRet, depth + 1);
                out << ": ";
                if (chance(30)) {
                    out << "return ";
                    emitExpr(out, fnRet, vars, loops, fnRet, depth + 2);
                } else {
                    out << "pass";
                }
                out << "\n";
            }
        }
    }

    void emitExpr(std::ostringstream &out, TypeId targetTy, const std::vector<VarInfo> &vars,
                  const std::vector<LoopInfo> &loops, TypeId fnRet, int depth) {
        if (depth >= 4) {
            emitLeaf(out, targetTy, vars);
            return;
        }

        // Pointer construction via `&` / `&stag` or `null`
        if (targetTy == ptrI64Ty_ || targetTy == ptrMutI64Ty_) {
            const bool needMut = (targetTy == ptrMutI64Ty_);
            std::vector<std::string> targets;
            for (const auto &v : vars) {
                if (v.type == TypeRegistry::kI64 && (!needMut || v.isMutable)) {
                    targets.push_back(v.name);
                }
            }
            if (!targets.empty() && chance(70)) {
                const auto &t =
                    targets[static_cast<size_t>(pickInt(0, static_cast<int>(targets.size()) - 1))];
                out << (needMut ? "(&mut " : "(&") << t << ")";
                return;
            }
            if (chance(50)) {
                out << "(null as " << tr_.format(targetTy) << ")";
                return;
            }
        }

        // Array construction (`[a, b, c, d]` or `[val; 4]`)
        if (targetTy == arr4I64Ty_ && chance(55)) {
            if (chance(50)) {
                out << "[";
                emitExpr(out, TypeRegistry::kI64, vars, loops, fnRet, depth + 2);
                out << "; 4]";
            } else {
                out << "[";
                for (int k = 0; k < 4; ++k) {
                    if (k > 0) out << ", ";
                    emitExpr(out, TypeRegistry::kI64, vars, loops, fnRet, depth + 2);
                }
                out << "]";
            }
            return;
        }

        // Record literal or associated constructor (`PairRec.make(...)`)
        if (targetTy == pairRecTy_ && chance(55)) {
            if (chance(40)) {
                out << "PairRec.make(";
                emitExpr(out, TypeRegistry::kI64, vars, loops, fnRet, depth + 2);
                out << ", ";
                emitExpr(out, TypeRegistry::kI32, vars, loops, fnRet, depth + 2);
                out << ")";
            } else {
                out << "(PairRec { b: ";
                emitExpr(out, TypeRegistry::kI32, vars, loops, fnRet, depth + 2);
                out << ", a: ";
                emitExpr(out, TypeRegistry::kI64, vars, loops, fnRet, depth + 2);
                out << " })";
            }
            return;
        }

        // Method call, indirect fn ptr call, extern C struct/packed/union roundtrip, or sizeof/alignof yielding `i64`
        if (targetTy == TypeRegistry::kI64 && chance(25)) {
            const int sub = pickInt(0, 6);
            if (sub == 0) {
                out << "(";
                emitExpr(out, pairRecTy_, vars, loops, fnRet, depth + 2);
                out << ").sum()";
            } else if (sub == 1) {
                out << "(";
                emitExpr(out, dataChoiceTy_, vars, loops, fnRet, depth + 2);
                out << ").tag_score()";
            } else if (sub == 2) {
                out << "(cfuzz_echo(CFuzz16 { a: ";
                emitExpr(out, TypeRegistry::kI64, vars, loops, fnRet, depth + 2);
                out << ", b: 1.5f64 }).a)";
            } else if (sub == 3) {
                out << "(sizeof(PairRec) + alignof(CFuzz16) + CFUZZ_SZ)";
            } else if (sub == 4) {
                out << "((fp_inc)(";
                emitExpr(out, TypeRegistry::kI64, vars, loops, fnRet, depth + 2);
                out << "))";
            } else if (sub == 5) {
                out << "(cfuzz_p9(CFuzzP9 { tag: 1u8, val: ";
                emitExpr(out, TypeRegistry::kI64, vars, loops, fnRet, depth + 2);
                out << " }).val)";
            } else {
                out << "(cfuzz_u8(CFuzzU8 { i: ";
                emitExpr(out, TypeRegistry::kI64, vars, loops, fnRet, depth + 2);
                out << " }).i)";
            }
            return;
        }

        // Slice creation from an existing `[4]i64` variable
        if (targetTy == sliceI64Ty_ && chance(60)) {
            std::vector<std::string> arrVars;
            for (const auto &v : vars) {
                if (v.type == arr4I64Ty_) arrVars.push_back(v.name);
            }
            if (!arrVars.empty()) {
                const auto &av =
                    arrVars[static_cast<size_t>(pickInt(0, static_cast<int>(arrVars.size()) - 1))];
                const int lo = pickInt(0, 2);
                const int hi = pickInt(lo, 4);
                out << "(" << av << "[" << lo << ".." << hi << "])";
                return;
            }
        }

        // Sub-slicing `str`
        if (targetTy == TypeRegistry::kStr && chance(40)) {
            out << "(TAG_STR[0.." << pickInt(0, 3) << "])";
            return;
        }

        // Field access, array indexing, `.len`, or deref yielding `i64`
        if (targetTy == TypeRegistry::kI64 && chance(35)) {
            const int sub = pickInt(0, 3);
            if (sub == 0) {
                for (const auto &v : vars) {
                    if (v.type == pairRecTy_) {
                        out << v.name << ".a";
                        return;
                    }
                }
            } else if (sub == 1) {
                for (const auto &v : vars) {
                    if (v.type == arr4I64Ty_) {
                        out << (chance(50) ? (v.name + "[" + std::to_string(pickInt(0, 3)) + "]")
                                           : (v.name + ".len"));
                        return;
                    }
                }
            } else if (sub == 2) {
                for (const auto &v : vars) {
                    if (v.type == ptrI64Ty_ || v.type == ptrMutI64Ty_) {
                        out << "(if " << v.name << " != null then *" << v.name << " else 0i64)";
                        return;
                    }
                }
            } else {
                out << "([10i64, 20i64, 30i64][" << pickInt(0, 2) << "])";
                return;
            }
        }

        const int kind = pickInt(0, 10);

        if (kind == 0 && depth >= 1 && chance(25)) {
            if (!loops.empty() && chance(50)) {
                const auto &lp =
                    loops[static_cast<size_t>(pickInt(0, static_cast<int>(loops.size()) - 1))];
                if (chance(40)) {
                    out << "(continue @" << lp.label << ")";
                } else if (lp.isWhile) {
                    out << "(break @" << lp.label << ")";
                } else {
                    out << "(break @" << lp.label << " ";
                    emitExpr(out, lp.breakType, vars, loops, fnRet, depth + 2);
                    out << ")";
                }
            } else {
                out << "(return ";
                emitExpr(out, fnRet, vars, loops, fnRet, depth + 2);
                out << ")";
            }
            return;
        }

        if (kind == 1) {
            out << "(if ";
            emitExpr(out, TypeRegistry::kBool, vars, loops, fnRet, depth + 1);
            out << " then ";
            emitExpr(out, targetTy, vars, loops, fnRet, depth + 1);
            out << " else ";
            emitExpr(out, targetTy, vars, loops, fnRet, depth + 1);
            out << ")";
            return;
        }

        if (kind == 2) {
            out << "(if ";
            const int arms = pickInt(1, 2);
            for (int a = 0; a < arms; ++a) {
                if (a > 0) out << " elif ";
                emitExpr(out, TypeRegistry::kBool, vars, loops, fnRet, depth + 2);
                out << " then ";
                emitExpr(out, targetTy, vars, loops, fnRet, depth + 1);
            }
            out << " else ";
            emitExpr(out, targetTy, vars, loops, fnRet, depth + 1);
            out << ")";
            return;
        }

        if (kind == 4 && (tr_.isNumeric(targetTy) || tr_.isBool(targetTy))) {
            TypeId srcTy = tr_.isBool(targetTy) ? TypeRegistry::kI32 : pickNumericType();
            out << "(";
            emitExpr(out, srcTy, vars, loops, fnRet, depth + 1);
            out << " as " << tr_.format(targetTy) << ")";
            return;
        }

        if (kind == 5) {
            for (const auto &h : helpers_) {
                if (h.retType == targetTy) {
                    if (chance(50) && !h.paramTypes.empty()) {
                        out << "(";
                        emitExpr(out, h.paramTypes[0], vars, loops, fnRet, depth + 2);
                        out << " |> " << h.name;
                        if (h.paramTypes.size() > 1) {
                            out << "(";
                            for (size_t i = 1; i < h.paramTypes.size(); ++i) {
                                if (i > 1) out << ", ";
                                emitExpr(out, h.paramTypes[i], vars, loops, fnRet, depth + 2);
                            }
                            out << ")";
                        }
                        out << ")";
                    } else {
                        out << h.name << "(";
                        for (size_t i = 0; i < h.paramTypes.size(); ++i) {
                            if (i > 0) out << ", ";
                            emitExpr(out, h.paramTypes[i], vars, loops, fnRet, depth + 2);
                        }
                        out << ")";
                    }
                    return;
                }
            }
        }

        if (kind == 6 && depth < 3) {
            out << "(do: ";
            auto innerVars = vars;
            const TypeId locTy = pickAnyType();
            const std::string locName = "b_" + std::to_string(varCounter_++);
            out << locName << ": " << tr_.format(locTy) << " := ";
            emitExpr(out, locTy, innerVars, loops, fnRet, depth + 2);
            out << "; ";
            innerVars.push_back(VarInfo{locName, locTy, false});
            emitExpr(out, targetTy, innerVars, loops, fnRet, depth + 1);
            out << ")";
            return;
        }

        if (kind == 7 && depth < 3 && chance(35)) {
            if (tr_.isUnit(targetTy)) {
                out << "asm volatile { \"nop\" }";
                return;
            }
            if (targetTy == TypeRegistry::kI64 && chance(50)) {
                if (chance(33)) {
                    out << "(eval_score(";
                    emitExpr(out, TypeRegistry::kI64, vars, loops, fnRet, depth + 2);
                    out << "))";
                } else if (chance(50)) {
                    out << "(GOpt.Some(gid(";
                    emitExpr(out, TypeRegistry::kI64, vars, loops, fnRet, depth + 2);
                    out << ")).or_val(G_RO + G_RW))";
                } else {
                    out << "(GWrap { val: ";
                    emitExpr(out, TypeRegistry::kI64, vars, loops, fnRet, depth + 2);
                    out << " }.val + G_OPT_STR.or_val(\"ok\").len)";
                }
                return;
            }
            if (targetTy == TypeRegistry::kI64 || targetTy == TypeRegistry::kU64 ||
                targetTy == TypeRegistry::kI32 || targetTy == TypeRegistry::kU32 ||
                targetTy == ptrI64Ty_) {
#if defined(__x86_64__) || defined(_M_X64) || defined(__i386__) || defined(_M_IX86)
                out << "(asm intel { \"mov $0, $1\" } in(\"r\"(";
#else
                out << "(asm { \"mov $0, $1\" } in(\"r\"(";
#endif
                emitExpr(out, targetTy, vars, loops, fnRet, depth + 2);
                out << ")) out(\"=r\": " << tr_.format(targetTy) << "))";
                return;
            }
        }

        if (tr_.isBool(targetTy)) {
            const int bChoice = pickInt(0, 5);
            if (bChoice == 0) {
                out << "(!";
                emitExpr(out, TypeRegistry::kBool, vars, loops, fnRet, depth + 1);
                out << ")";
            } else if (bChoice == 1) {
                out << "(";
                emitExpr(out, TypeRegistry::kBool, vars, loops, fnRet, depth + 1);
                out << (chance(50) ? " && " : " || ");
                emitExpr(out, TypeRegistry::kBool, vars, loops, fnRet, depth + 1);
                out << ")";
            } else if (bChoice == 2) {
                out << "(";
                emitExpr(out, TypeRegistry::kStr, vars, loops, fnRet, depth + 1);
                out << (chance(50) ? " == " : " != ");
                emitExpr(out, TypeRegistry::kStr, vars, loops, fnRet, depth + 1);
                out << ")";
            } else if (bChoice == 3) {
                out << "(";
                emitExpr(out, tagChoiceTy_, vars, loops, fnRet, depth + 1);
                out << (chance(50) ? " == " : " != ");
                emitExpr(out, tagChoiceTy_, vars, loops, fnRet, depth + 1);
                out << ")";
            } else {
                const TypeId cmpTy = pickNumericType();
                static constexpr const char *kCmps[] = {"==", "!=", "<", "<=", ">", ">="};
                out << "(";
                emitExpr(out, cmpTy, vars, loops, fnRet, depth + 1);
                out << " " << kCmps[static_cast<size_t>(pickInt(0, 5))] << " ";
                emitExpr(out, cmpTy, vars, loops, fnRet, depth + 1);
                out << ")";
            }
            return;
        }

        if (tr_.isConcreteInt(targetTy)) {
            const int opChoice = pickInt(0, 9);
            if (opChoice == 0) {
                out << "(~";
                emitExpr(out, targetTy, vars, loops, fnRet, depth + 1);
                out << ")";
            } else if (opChoice == 1 && tr_.isSignedInt(targetTy)) {
                out << "(-";
                emitExpr(out, targetTy, vars, loops, fnRet, depth + 1);
                out << ")";
            } else {
                static constexpr const char *kOps[] = {"+", "-", "*", "&", "|", "^", "<<", ">>"};
                out << "(";
                emitExpr(out, targetTy, vars, loops, fnRet, depth + 1);
                out << " " << kOps[static_cast<size_t>(pickInt(0, 7))] << " ";
                emitExpr(out, targetTy, vars, loops, fnRet, depth + 1);
                out << ")";
            }
            return;
        }

        if (tr_.isConcreteFloat(targetTy)) {
            static constexpr const char *kOps[] = {"+", "-", "*", "/"};
            out << "(";
            emitExpr(out, targetTy, vars, loops, fnRet, depth + 1);
            out << " " << kOps[static_cast<size_t>(pickInt(0, 3))] << " ";
            emitExpr(out, targetTy, vars, loops, fnRet, depth + 1);
            out << ")";
            return;
        }

        emitLeaf(out, targetTy, vars);
    }

    void emitLeaf(std::ostringstream &out, TypeId targetTy, const std::vector<VarInfo> &vars) {
        std::vector<std::string> matching;
        for (const auto &v : vars) {
            if (v.type == targetTy) {
                matching.push_back(v.name);
            }
        }
        if (!matching.empty() && chance(60)) {
            out << matching[static_cast<size_t>(pickInt(0, static_cast<int>(matching.size()) - 1))];
        } else {
            emitLiteral(out, targetTy);
        }
    }

    std::mt19937_64 rng_;
    TypeRegistry tr_;
    RecordId pairRecId_ = kInvalidRecordId;
    RecordId emptyRecId_ = kInvalidRecordId;
    RecordId nodeRecId_ = kInvalidRecordId;
    ChoiceId tagChoiceId_ = kInvalidChoiceId;
    ChoiceId dataChoiceId_ = kInvalidChoiceId;
    TypeId pairRecTy_ = TypeRegistry::kError;
    TypeId emptyRecTy_ = TypeRegistry::kError;
    TypeId nodeRecTy_ = TypeRegistry::kError;
    TypeId tagChoiceTy_ = TypeRegistry::kError;
    TypeId dataChoiceTy_ = TypeRegistry::kError;
    TypeId arr4I64Ty_ = TypeRegistry::kError;
    TypeId sliceI64Ty_ = TypeRegistry::kError;
    TypeId ptrI64Ty_ = TypeRegistry::kError;
    TypeId ptrMutI64Ty_ = TypeRegistry::kError;
    TypeId fnI64Ty_ = TypeRegistry::kError;

    std::vector<HelperSig> helpers_;
    uint32_t varCounter_ = 0;
    uint32_t labelCounter_ = 0;
};

} // namespace

STAG_TEST(fuzz_raw_bytes_and_adversarial_inputs) {
    std::mt19937_64 rng(0xB0C5F022ULL);
    std::string detail;

    const std::vector<std::string> adversarial = {
        "",
        "/* /* /* unterminated",
        std::string(2000, '('),
        std::string(2000, '{'),
        "fn f() { " + std::string(1000, '-') + "1; }",
        "fn f() -> i64 => " + std::string(500, '!') + "true;",
        "fn f() { @a: loop { @b: loop { break @a break @b 1; } } }",
        "0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF",
        "1e9999999999999999999999",
        std::string("\x00\xFF\xFE\xC0\xAF\xED\xA0\x80", 8),
        "fn main() -> i32 => 1 |> 2 |> 3 |> ;",
        "fn f() -> i64 { when { else => else => 1 } }",
        "fn f() -> i64 => asm { \"mov $999999999999999999999999, $0\" out(\"=r\") -> i64 };",
        "fn f(x: i64) -> i64 => asm { \"\\0\" out(\"=r\") -> i64 in(\"r\") x };",
        "fn f(x: i64) { asm { \"nop\" in(\"0\") x in(\"=r\") x clobber(\"a,b\") intel att } }",
        "fn f() { asm { \"unterminated\n\" } }",
        "record A { b: B } record B { c: [4]C } record C { a: A }",
        "fn f() { let _a: [99999999999999999]i64 = [0; 99999999999999999]; }",
        "fn f() -> " + std::string(400, '^') + "i64 => null;",
        "fn f(p: ^i64) { p.^ = 1; let _q = &stag p.^; let _r = &(1 + 2); }",
        "const A: i64 = B + 1; const B: i64 = A + 1; fn f() -> i64 => A;",
        "const Z: i64 = 1 / 0; const M: i64 = -9223372036854775808 / -1; fn f() -> i64 => Z + M;",
        "choice Empty {} fn f(p: ^Empty) -> i64 => when p.^ { else => 1 };",
        "choice Bad { Self(Bad) } record R { b: Bad }",
        "fn f(s: str) -> i64 { when s { \"a\" => 1, \"a\" => 2 } }",
        "fn f() { let a = [1, 2]; let _s = a[5..1]; let _t: []stag i64 = a[..]; }",
        "use a::b::c; pub use x; import legacy; on Unknown { fn f(&self) {} }",
        "fn f() -> i64 { defer { return 1; } loop { defer { break; } } 0 }",
        "fn f(&stag self) { defer if 123 => self; }",
        "extern record O; fn f(x: O) -> O => O {};",
        "extern record E {} extern fn v(x: i32, ...) -> i32 { x }",
        "extern fn bad(a: str, b: []i32) -> i32; fn f() { let p: fn(i32) -> i32 = bad; }",
        "extern let g: i32; fn f() { g = sizeof(unknown); }",
        "fn f() -> i64 => (null as fn(i64) -> i64)(1) + alignof(i64);",
        "const X: f32 = 1e100; const Y: i64 = 1e30 as i64; const Z: u64 = (-1.0) as u64;",
        "fn f() { let _a: f32 = 1e100; let _b = 1e100f32; }",
        "const N: i64 = sizeof(Buf); record Buf { d: [N]u8 }",
        "record Cyc { c: Cyc } const S: i64 = sizeof(Cyc);",
        "extern union U { a: i32, b: f32 } fn f() -> U => U { a: 1, b: 2.0 };",
        "extern packed record P { a: u8, b: i64 } fn f(p: P) -> ^i64 => &p.b;",
        "extern \"bogus\" fn bad(); extern \"stdcall\" fn wrong_cc(x: i32) -> i32;",
        "extern record BadArr { a: [0]u8 }",
        "fn sc(a: bool, b: bool) -> bool => (a &&& & return false) || b;",
        "fn sc2(a: bool, b: bool) -> bool => (a && (& & return false)) || b;",
        "fn dr(a: bool) -> bool { (return false).^ = 1; a }",
        "fn dr2(a: bool) -> bool => a && &(return false).^;",
        "record W<T> { x: T } fn inf<T>(v: T) -> i64 => inf(W { x: v }); fn main() -> i32 => inf(1) as i32;",
        "const fn spin() -> i64 { loop {} } const X: i64 = spin();",
        "const fn rec(n: i64) -> i64 => rec(n + 1); static S: i64 = rec(0);",
        "const fn esc() -> ^i64 { let x: i64 = 1; &x } static P: ^i64 = esc();",
        "record Bad<T> { a: Bad<T> } fn f(b: Bad<i64>) {}",
        "choice O<T> { N, S(T) } fn f(x: O<O<O<O<i64>>>>) -> i64 => 0;",
        "extern fn gf<T>(x: T) -> T; extern const fn ecf() -> i32 => 0;",
        "fn id<T>(x: T) -> T => x; fn f() { let _ = id::<i64, i32>(1); let _ = id(); }",
        "static RO: i64 = 1; fn f() { RO = 2; }",
        "trait A: B {} trait B: A {} on i64 for A {}",
        "trait T { fn m(&self) -> i64; } on never for T { fn m(&self) -> i64 => 0; }",
        "trait A { fn f(&self) -> i64; } trait B { fn f(&self) -> i64; } on i64 for A { fn f(&self) -> i64 => 1; } on i64 for B { fn f(&self) -> i64 => 2; } fn main() -> i32 { let x: i64 = 1; x.f() as i32 }",
        "trait T { fn req(&self) -> Self; } on i64 for T {}",
        "trait Missing {} fn f<T: Unknown + Missing>(x: T) -> T => x; fn main() -> i32 => f(1) as i32;",
    };

    for (const auto &s : adversarial) {
        STAG_CHECK(checkArbitraryInputSoundness(s, detail));
        if (!detail.empty()) {
            std::cerr << "Adversarial ICE:\n" << detail << "\n";
            detail.clear();
        }
    }

    static constexpr const char kAlphabet[] =
        "abcdefghijklmnopqrstuvwxyz0123456789_ \t\n(){}[],:;->=|+*/%&^~!<>@.\"";
    const int rawCount = 5000 * fuzzScale();
    for (int i = 0; i < rawCount; ++i) {
        const size_t len = static_cast<size_t>(rng() % 256);
        std::string buf(len, '\0');
        if (i % 4 == 0) {
            for (size_t j = 0; j < len; ++j) {
                buf[j] = static_cast<char>(rng() & 0xFF);
            }
        } else {
            for (size_t j = 0; j < len; ++j) {
                buf[j] = kAlphabet[rng() % (sizeof(kAlphabet) - 1)];
            }
        }
        if (!checkArbitraryInputSoundness(buf, detail)) {
            STAG_CHECK(false);
            std::cerr << "Raw fuzz ICE at iteration " << i << ":\n" << detail << "\n";
            return;
        }
    }
}

STAG_TEST(fuzz_mutated_seed_corpus) {
    const std::vector<std::string> seeds = {
        "fn f(x: i64) -> i64 => when { x < 0 => -x, else => x, }; fn main() -> i32 => f(-5) as i32;",
        "fn g(stag a: i32, b: i32) -> i32 { @l: loop { if a > b { break @l a; } a += 1; } }",
        "fn p(x: i64) -> i64 => x + 1; fn main() -> i32 => (1 |> p |> p) as i32;",
        "extern fn exit(c: i32) -> never; fn main() { if false { exit(1); } }",
        "fn sc(a: bool, b: bool) -> bool => (a && return false) || b;",
        "fn a(x: i64) -> i64 => asm { \"mov $0, $1\" out(\"=r\") -> i64 in(\"r\") x intel clobber(\"cc\") };",
        "record N { v: i64, next: ^N } fn f(p: ^stag N) -> i64 { if p != null { p.v += 1; p.v } else { 0 } }",
        "fn arr(stag a: [4]i64) -> i64 { let p = &stag a[1]; p.^ += a.len; a[1] }",
        "const N: i64 = 4; fn sl(stag a: [N]i64) -> i64 { let s: []stag i64 = a[1..3]; s[0] = 9; s.len }",
        "choice C { U, T(i64), R { k: str } } fn m(c: C) -> i64 => when c { C::U => 0, C::T(x) => x, C::R { k } => k.len };",
        "record V { x: i64 } on V { pub fn get(&self) -> i64 => self.x; pub fn inc(&stag self) { self.x += 1; } } fn f() -> i64 { stag v = V { x: 1 }; defer if true => v.inc(); v.get() }",
        "extern record C2 { a: i32, b: f32 } extern fn cb(x: C2) -> C2 => x; extern let cg: i32; fn f() -> i64 { let fp: extern fn(C2) -> C2 = cb; (fp(C2 { a: cg, b: 1.0 }).a as i64) + sizeof(C2) }",
        "extern fn vf(s: ^u8, ...) -> i32; fn id(x: i64) -> i64 => x; fn main() -> i32 { let fp: fn(i64) -> i64 = id; let _ = vf(\"%d\".ptr, 1i8, 2.0f32); fp(4) as i32 }",
        "extern packed record P { t: u8, v: i64 } extern union U { a: i64, b: f64 } extern \"sysv64\" fn sf(p: P, u: U) -> U => U { a: p.v + u.a };",
        "choice Opt<T> { None, Some(T) } on Opt<T> { fn map<U>(&self, f: fn(T) -> U) -> Opt<U> => when self.^ { Opt::Some(v) => Opt::Some(f(v)), Opt::None => Opt::None }; } fn id<T>(x: T) -> T => x; fn main() -> i32 { let o: Opt<Opt<i64>> = Opt::Some(Opt::Some(id(42))); 0 }",
        "const fn fib(n: i64) -> i64 { if n <= 1 { n } else { fib(n - 1) + fib(n - 2) } } static S: [fib(4)]i64 = [1; fib(4)]; static stag C: i64 = fib(5); fn main() -> i32 { C += S[0]; C as i32 }",
        "trait Ord { fn cmp(&self, o: ^Self) -> i32; } on i64 for Ord { fn cmp(&self, o: ^Self) -> i32 => 0; } fn mx<T: Ord>(a: T, b: T) -> T { if a.cmp(&b) >= 0 { a } else { b } }",
    };

    static constexpr const char *kSnippets[] = {
        "trait ", " for ", "Self", ": Ord ", "T: Eq + Ord", "fn ", "const fn ", "static ", "static stag ", "pub static ", "::<i64>", "<T>", "<T, U>",
        "Option<Option<i64>>", "extern ", "extern \"C\" ", "extern \"win64\" ", "extern \"sysv64\" ",
        "extern \"stdcall\" ", "extern \"fastcall\" ", "extern fn(", "extern record ",
        "extern union ", "extern packed record ", "packed ", "union ", "extern let ", "extern stag ",
        "sizeof(", "alignof(", "...", "pub ", "use ", "kit::", "on ", "self", "&self", "&stag self",
        "defer ", "defer if ",
        "const ", "record ", "choice ", "str ", "let ", "stag ", "if ", "else ", "when ",
        "loop ", "while ", "break ", "continue ", "return ", "null ", "asm { ", "in(\"r\") ",
        "out(\"=r\") -> i64 ", "clobber(\"cc\") ", "volatile ", "intel ", "att ", "\"nop\" ",
        "\"$0\" ", "@a: ", "@a ", "::", "..", "=> ", "-> ", "|> ", "as i32 ", "as ^i64 ",
        "as bool ", "() ", "&stag ", "&", ".^", ".len", ".ptr", "[]stag ", "[]i64", "[4]i64",
        "[0; 4]", "&& ", "|| ", "==", "<", "{", "}", "(", ")", "[", "]", ";", ",", "0xFF",
        "-128i8", "1.5f32",
    };

    std::mt19937_64 rng(0x5EED1234ULL);
    std::string detail;

    const int mutCount = 5000 * fuzzScale();
    for (int i = 0; i < mutCount; ++i) {
        std::string s = seeds[rng() % seeds.size()];
        const int mutations = static_cast<int>(1 + (rng() % 5));
        for (int m = 0; m < mutations; ++m) {
            const uint64_t op = rng() % 4;
            if (op == 0 && !s.empty()) {
                const size_t pos = rng() % s.size();
                const size_t count = 1 + (rng() % std::min<size_t>(8, s.size() - pos));
                s.erase(pos, count);
            } else if (op == 1) {
                const size_t pos = s.empty() ? 0 : (rng() % (s.size() + 1));
                const char *snip = kSnippets[rng() % (sizeof(kSnippets) / sizeof(kSnippets[0]))];
                s.insert(pos, snip);
            } else if (op == 2 && !s.empty()) {
                const size_t pos = rng() % s.size();
                s[pos] = static_cast<char>(32 + (rng() % 95));
            } else if (op == 3 && s.size() >= 4) {
                const size_t pos = rng() % s.size();
                const size_t len = 1 + (rng() % std::min<size_t>(12, s.size() - pos));
                const std::string sub = s.substr(pos, len);
                s.insert(rng() % (s.size() + 1), sub);
            }
        }
        if (!checkArbitraryInputSoundness(s, detail)) {
            STAG_CHECK(false);
            std::cerr << "Mutation fuzz ICE at iteration " << i << "\nSource:\n"
                      << s << "\nDetail:\n"
                      << detail << "\n";
            return;
        }
    }
}

STAG_TEST(fuzz_grammar_directed_valid_programs_and_codegen) {
    ValidProgramGenerator gen(0xCAFEBABE2026ULL);
    Driver driver;

    namespace fs = std::filesystem;
    const fs::path tmpObj = fs::temp_directory_path() / "stag_fuzz_obj.o";

    const int genCount = 3000 * fuzzScale();
    for (int i = 0; i < genCount; ++i) {
        const std::string program = gen.generateProgram();
        if ((i % 25) == 0) {
            std::string formatted;
            std::string fmtErr;
            if (!checkFormatIdempotentAndAstEqual(program, formatted, fmtErr)) {
                STAG_CHECK(false);
                std::cerr << "Grammar fuzz formatter check failed at iteration " << i << ": "
                          << fmtErr << "\nProgram:\n" << program << "\n";
                return;
            }
        }

        for (OptLevel opt : {OptLevel::O0, OptLevel::O2}) {
            CompileOptions opts;
            opts.allowLegacyBlocks = true;
            opts.emit = EmitKind::LlvmIr;
            opts.optLevel = opt;
            opts.debugInfo = ((i % 3) == 0);
            opts.runtimeChecks = ((i % 2) == 0);

            llvm::LLVMContext ctx;
            SourceManager sm;
            DiagnosticEngine diags;
            auto res = driver.compileBuffer("<gen_fuzz>", program, opts, ctx, sm, diags);
            if (!res.success || diags.hasErrors() || !res.module) {
                STAG_CHECK(false);
                std::cerr << "Grammar fuzz failed at iteration " << i << " (opt="
                          << static_cast<int>(opt) << ")\n"
                          << diags.renderToString(sm, false) << "\nProgram:\n"
                          << program << "\n";
                return;
            }

            if (i < 25 && opt == OptLevel::O2) {
                if (!emitTargetFile(*res.module, "", OptLevel::O2, OutputKind::ObjectFile,
                                    tmpObj.string(), diags)) {
                    STAG_CHECK(false);
                    std::cerr << "Object emission failed at iteration " << i << ":\n"
                              << diags.renderToString(sm, false) << "\n";
                    return;
                }
            }
        }
    }

    std::error_code ec;
    fs::remove(tmpObj, ec);
}

STAG_TEST(fuzz_multi_abi_random_c_signatures) {
    // Grammar-directed random C ABI signature fuzzer across ALL 7 supported target ABIs!
    // Generates random extern records, packed records, unions, nested structs, scalars,
    // variadics, and 1..10-parameter functions (triggering register exhaustion, sret, byval,
    // HFA, RV64 FP pairs, and WASM32 unwrapping) and verifies LLVM IR at -O0 and -O2!
    static const std::vector<std::string> kTargets = {
        "x86_64-w64-windows-gnu",
        "x86_64-unknown-linux-gnu",
        "aarch64-unknown-linux-gnu",
        "aarch64-apple-darwin",
        "aarch64-w64-windows-gnu",
        "riscv64-unknown-linux-gnu",
        "i686-pc-windows-gnu",
        "i686-pc-windows-msvc",
        "i686-unknown-linux-gnu",
        "armv7-unknown-linux-gnueabihf",
        "wasm32-unknown-unknown",
    };

    static const std::vector<std::string> kPrimTypes = {
        "i8", "u8", "i16", "u16", "i32", "u32", "i64", "u64", "f32", "f64", "bool", "*u8",
    };

    auto litForType = [](const std::string &t) -> std::string {
        if (t == "bool") return "true";
        if (t == "f32") return "1.5f32";
        if (t == "f64") return "2.5f64";
        if (t == "*u8") return "(null as *u8)";
        if (t == "i8") return "1i8";
        if (t == "u8") return "2u8";
        if (t == "i16") return "3i16";
        if (t == "u16") return "4u16";
        if (t == "i32") return "5i32";
        if (t == "u32") return "6u32";
        if (t == "i64") return "7i64";
        return "8u64";
    };

    std::mt19937_64 rng(0xC0AB1F02ULL);
    Driver driver;
    const int cases = 500 * fuzzScale();

    for (int i = 0; i < cases; ++i) {
        const std::string &triple = kTargets[static_cast<size_t>(i) % kTargets.size()];
        std::ostringstream src;

        struct AggInfo {
            std::string name;
            bool isUnion = false;
            std::vector<std::pair<std::string, std::string>> fields;
        };
        std::vector<AggInfo> aggs;

        const int numAggs = 2 + static_cast<int>(rng() % 3);
        for (int a = 0; a < numAggs; ++a) {
            AggInfo ag;
            ag.name = "A" + std::to_string(a);
            ag.isUnion = (rng() % 4 == 0);
            const bool isPacked = !ag.isUnion && (rng() % 4 == 0);
            src << "extern " << (isPacked ? "packed " : "") << (ag.isUnion ? "union " : "record ")
                << ag.name << ":\n";
            const int nf = 1 + static_cast<int>(rng() % 5);
            for (int f = 0; f < nf; ++f) {
                std::string fName = "f" + std::to_string(f);
                std::string fTy;
                if (!aggs.empty() && (rng() % 4 == 0)) {
                    fTy = aggs[rng() % aggs.size()].name;
                } else if (rng() % 6 == 0) {
                    const int arrLen = 1 + static_cast<int>(rng() % 4);
                    fTy = "[" + std::to_string(arrLen) + "]" + kPrimTypes[rng() % kPrimTypes.size()];
                } else {
                    fTy = kPrimTypes[rng() % kPrimTypes.size()];
                }
                ag.fields.emplace_back(fName, fTy);
                src << "    " << fName << ": " << fTy << "\n";
            }
            src << "\n";
            aggs.push_back(std::move(ag));
        }

        auto makeExprFor = [&](const std::string &ty, auto &self) -> std::string {
            if (!ty.empty() && ty[0] == '[') {
                const auto closePos = ty.find(']');
                const std::string lenStr = ty.substr(1, closePos - 1);
                const std::string elTy = ty.substr(closePos + 1);
                return "[" + self(elTy, self) + "; " + lenStr + "]";
            }
            for (const auto &ag : aggs) {
                if (ag.name == ty) {
                    std::string s = ag.name + " { ";
                    if (ag.isUnion) {
                        const auto &f = ag.fields[rng() % ag.fields.size()];
                        s += f.first + ": " + self(f.second, self) + " ";
                    } else {
                        for (size_t fi = 0; fi < ag.fields.size(); ++fi) {
                            if (fi > 0) s += ", ";
                            s += ag.fields[fi].first + ": " + self(ag.fields[fi].second, self);
                        }
                        s += " ";
                    }
                    s += "}";
                    return s;
                }
            }
            return litForType(ty);
        };

        auto pickParamType = [&]() -> std::string {
            if (rng() % 2 == 0) return aggs[rng() % aggs.size()].name;
            return kPrimTypes[rng() % kPrimTypes.size()];
        };

        const int nParams = 1 + static_cast<int>(rng() % 9);
        std::vector<std::string> pTypes;
        for (int p = 0; p < nParams; ++p) pTypes.push_back(pickParamType());
        const bool retUnit = (rng() % 5 == 0);
        const std::string retTy = retUnit ? "unit" : pickParamType();

        std::string ccClause;
        if (triple.rfind("x86_64-", 0) == 0) {
            const uint64_t r = rng() % 3;
            if (r == 1) ccClause = "\"win64\" ";
            else if (r == 2) ccClause = "\"sysv64\" ";
        } else if (triple.rfind("i686-", 0) == 0) {
            const uint64_t r = rng() % 3;
            if (r == 1) ccClause = "\"stdcall\" ";
            else if (r == 2) ccClause = "\"fastcall\" ";
        }

        src << "extern " << ccClause << "func target_fn(";
        for (int p = 0; p < nParams; ++p) {
            if (p > 0) src << ", ";
            src << "p" << p << ": " << pTypes[static_cast<size_t>(p)];
        }
        src << ")";
        if (!retUnit) src << " -> " << retTy;
        src << ":\n";
        if (!retUnit) {
            src << "    " << makeExprFor(retTy, makeExprFor) << "\n\n";
        } else {
            src << "    pass\n\n";
        }

        src << "extern func var_fn(x: i64, y: i64, z: i64, w: i64, k: i64, ...) -> i32\n\n";
        src << "func main() -> i32:\n";
        src << "    fp := target_fn\n";
        src << "    _ := target_fn(";
        for (int p = 0; p < nParams; ++p) {
            if (p > 0) src << ", ";
            src << makeExprFor(pTypes[static_cast<size_t>(p)], makeExprFor);
        }
        src << ")\n";
        src << "    _ := fp(";
        for (int p = 0; p < nParams; ++p) {
            if (p > 0) src << ", ";
            src << makeExprFor(pTypes[static_cast<size_t>(p)], makeExprFor);
        }
        src << ")\n";
        src << "    _ := var_fn(1, 2, 3, 4, 5, "
            << makeExprFor(aggs[0].name, makeExprFor) << ", 1i8, 2.5f32)\n";
        src << "    sizeof(" << aggs[0].name << ") as i32\n";

        const std::string prog = src.str();
        if ((i % 20) == 0) {
            std::string formatted, fmtErr;
            if (!checkFormatIdempotentAndAstEqual(prog, formatted, fmtErr)) {
                STAG_CHECK(false);
                std::cerr << "Multi-ABI fuzz formatter failed at iter " << i << ": " << fmtErr
                          << "\nProgram:\n" << prog << "\n";
                return;
            }
        }
        for (OptLevel opt : {OptLevel::O0, OptLevel::O2}) {
            CompileOptions opts;
            opts.allowLegacyBlocks = true;
            opts.emit = EmitKind::LlvmIr;
            opts.optLevel = opt;
            opts.debugInfo = ((i % 3) == 0);
            opts.runtimeChecks = ((i % 2) == 0);
            opts.targetTriple = triple;
            llvm::LLVMContext ctx;
            SourceManager sm;
            DiagnosticEngine diags;
            auto res = driver.compileBuffer("<abi_fuzz>", prog, opts, ctx, sm, diags);
            if (!res.success || diags.hasErrors() || !res.module) {
                STAG_CHECK(false);
                std::cerr << "Multi-ABI fuzz failed at iter " << i << " target=" << triple
                          << " opt=" << static_cast<int>(opt) << "\n"
                          << diags.renderToString(sm, false) << "\nProgram:\n"
                          << prog << "\n";
                return;
            }
            if (i < 33 && opt == OptLevel::O2) {
                const std::string tmpAsm =
                    (std::filesystem::temp_directory_path() / "stag_abi_fuzz.s").string();
                if (!emitTargetFile(*res.module, triple, OptLevel::O2, OutputKind::AssemblyFile,
                                    tmpAsm, diags)) {
                    STAG_CHECK(false);
                    std::cerr << "Multi-ABI asm failed at iter " << i << " target=" << triple
                              << "\n" << diags.renderToString(sm, false) << "\nProgram:\n"
                              << prog << "\n";
                    return;
                }
                std::error_code ec;
                std::filesystem::remove(tmpAsm, ec);
            }
        }
    }
}

STAG_TEST(fuzz_phase9_drop_for_closures_and_optional_semis) {
    // Fuzzes Phase 9 features together: Drop RAII (record, choice, array, conditional move,
    // overwrite, defer interleaving), `for` loops (ranges, inclusive ranges, arrays, slices,
    // custom iterators), stateless & capturing closures, optional semicolons, `-g`, and `--unchecked`.
    const int kIters = 400 * fuzzScale();
    std::mt19937_64 rng(0xB0C59999CAFEBABEULL);
    Driver driver;

    for (int iter = 0; iter < kIters; ++iter) {
        std::ostringstream src;
        src << "static var DROP_ACC: i64 = 0\n";
        src << "record Res:\n    id: i64\n";
        src << "attach Res : Drop:\n    func drop(mut self):\n        DROP_ACC += self.id\n";
        src << "record PairRes:\n    a: Res\n    b: Res\n";
        src << "choice Opt[T]:\n    None\n    Some(T)\n";
        src << "choice MaybeRes:\n    Empty\n    One(Res)\n    Two { x: Res, y: Res }\n";
        src << "record Step:\n    cur: i64\n    end: i64\n\n"
            << "    func next(mut self) -> Opt[i64]:\n"
            << "        if self.cur >= self.end:\n"
            << "            return Opt.None\n"
            << "        v := self.cur\n"
            << "        self.cur += 1\n"
            << "        Opt.Some(v)\n";
        src << "func take_res(r: Res):\n    DROP_ACC += r.id\n";
        src << "func run_cb[F](n: i64, f: F) -> i64 = f(n)\n";
        src << "func main() -> i32:\n";
        src << "    var acc: i64 = " << (rng() % 20) << "\n";

        const int nBlocks = 2 + static_cast<int>(rng() % 4);
        for (int b = 0; b < nBlocks; ++b) {
            const int kind = static_cast<int>(rng() % 6);
            if (kind == 0) {
                src << "    do:\n";
                src << "        var r = Res { id: " << (1 + rng() % 9) << " }\n";
                src << "        defer:\n            acc += 1\n";
                if (rng() % 2 == 0) {
                    src << "        if acc >= 0:\n            take_res(r)\n";
                }
                src << "        r = Res { id: " << (1 + rng() % 9) << " }\n";
                src << "        acc += r.id\n";
            } else if (kind == 1) {
                src << "    do:\n";
                const int variant = static_cast<int>(rng() % 3);
                if (variant == 0) {
                    src << "        m := MaybeRes.Empty\n";
                } else if (variant == 1) {
                    src << "        m := MaybeRes.One(Res { id: 3 })\n";
                } else {
                    src << "        m := MaybeRes.Two { x: Res { id: 4 }, y: Res { id: 5 } }\n";
                }
                src << "        match m:\n";
                src << "            case MaybeRes.One(g): acc += g.id\n";
                src << "            case MaybeRes.Two { x }: acc += x.id\n";
                src << "            else: acc += 1\n";
            } else if (kind == 2) {
                const bool incl = ((rng() % 2) == 0);
                const int hi = 1 + static_cast<int>(rng() % 5);
                src << "    for i in 0" << (incl ? "..=" : "..") << hi << ":\n";
                src << "        _g := Res { id: i }\n";
                if (rng() % 2 == 0) {
                    src << "        if i == 2:\n            continue\n";
                }
                src << "        acc += i\n";
            } else if (kind == 3) {
                src << "    do:\n";
                src << "        var arr = [1, 2, 3, 4]\n";
                src << "        for p in &mut arr:\n            *p += 1\n";
                src << "        for v in arr[0..=2]:\n            acc += v\n";
                src << "        for k in Step { cur: 0, end: 3 }:\n            acc += k\n";
            } else if (kind == 4) {
                src << "    do:\n";
                src << "        k: i64 := " << (1 + rng() % 7) << "\n";
                src << "        f := func(v: i64) -> i64:\n"
                    << "            acc += v + k\n"
                    << "            acc\n";
                src << "        _ := run_cb(5, f)\n";
                src << "        fp: func(i64) -> i64 := func(z) = z * 2\n";
                src << "        acc += fp(k)\n";
            } else {
                src << "    do:\n";
                src << "        _p := PairRes { a: Res { id: 1 }, b: Res { id: 2 } }\n";
                src << "        _a := [Res { id: 7 }, Res { id: 8 }]\n";
                src << "        Res { id: 9 };\n";
            }
        }
        src << "    (acc + DROP_ACC) as i32\n";

        const std::string prog = src.str();
        if ((iter % 20) == 0) {
            std::string formatted, fmtErr;
            if (!checkFormatIdempotentAndAstEqual(prog, formatted, fmtErr)) {
                STAG_CHECK(false);
                std::cerr << "Phase 9 fuzz formatter failed at iter " << iter << ": " << fmtErr
                          << "\nProgram:\n" << prog << "\n";
                return;
            }
        }
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::LlvmIr;
        opts.optLevel = ((iter % 2) == 0) ? OptLevel::O0 : OptLevel::O2;
        opts.debugInfo = ((iter % 3) == 0);
        opts.runtimeChecks = ((iter % 2) == 0);
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = driver.compileBuffer("<p9_fuzz>", prog, opts, ctx, sm, diags);
        if (!res.success || diags.hasErrors() || !res.module) {
            STAG_CHECK(false);
            std::cerr << "Phase 9 fuzz failed at iter " << iter << "\n"
                      << diags.renderToString(sm, false) << "\nProgram:\n"
                      << prog << "\n";
            return;
        }
    }
}

STAG_TEST(fuzz_phase10_assoc_ops_try_coercion_and_intrinsics) {
    // Fuzzes Phase 10 features together: associated types, built-in operator overloading
    // (Add/Sub/Mul/Div/Rem/Neg/Eq/Ord/Index/IndexMut), `?` error propagation with Drop + defer,
    // ^stag T -> ^T and []stag T -> []T auto-coercion, typed pointer arithmetic, and low-level
    // stdlib intrinsics (slice_from_raw, str_from_raw, ptr_read, ptr_write, drop_in_place,
    // forget, mem_copy, mem_move, mem_set, trap), across -O0/-O2, -g, and --unchecked.
    const int kIters = 400 * fuzzScale();
    std::mt19937_64 rng(0xB0C51010DEADBEEFULL);
    Driver driver;

    for (int iter = 0; iter < kIters; ++iter) {
        std::ostringstream src;
        src << "static var ACC: i64 = 0\n";
        src << "record DropItem:\n    id: i64\n";
        src << "attach DropItem : Drop:\n    func drop(mut self):\n        ACC += self.id\n";
        src << "choice Opt[T]:\n    None\n    Some(T)\n";
        src << "choice Res[T, E]:\n    Ok(T)\n    Err(E)\n";
        src << "trait Wrap:\n    type Out\n    func unwrap_val(in self) -> Self.Out\n";
        src << "record Num:\n    v: i64\n";
        src << "attach Num : Wrap:\n    type Out = i64\n    func unwrap_val(in self) -> Self.Out = self.v\n";
        src << "attach Num : Add:\n    type Output = Num\n    func add(in self, r: Num) -> Self.Output = Num { v: self.v + r.v }\n";
        src << "attach Num : Sub:\n    type Output = Num\n    func sub(in self, r: Num) -> Self.Output = Num { v: self.v - r.v }\n";
        src << "attach Num : Mul:\n    type Output = Num\n    func mul(in self, r: Num) -> Self.Output = Num { v: self.v * r.v }\n";
        src << "attach Num : Neg:\n    type Output = Num\n    func neg(in self) -> Self.Output = Num { v: -self.v }\n";
        src << "attach Num : Eq:\n    func eq(in self, o: *Num) -> bool = self.v == o.v\n";
        src << "attach Num : Ord:\n    func cmp(in self, o: *Num) -> i32 = if self.v < o.v then -1i32 elif self.v > o.v then 1i32 else 0i32\n";
        src << "record Pair:\n    a: i64\n    b: i64\n";
        src << "attach Pair : Index:\n    type Output = i64\n    func index(in self, i: i64) -> *Self.Output = if i == 0 then &self.a else &self.b\n";
        src << "attach Pair : IndexMut:\n    func index_mut(mut self, i: i64) -> *mut Self.Output = if i == 0 then &mut self.a else &mut self.b\n";
        src << "func get_out[W: Wrap](w: *W) -> W.Out = w.unwrap_val()\n";
        src << "func rd_ptr(p: *i64) -> i64 = *p\n";
        src << "func rd_slice(s: []i64) -> i64:\n    var t: i64 = 0\n    for x in s:\n        t += x\n    t\n";
        src << "func fallible(n: i64) -> Res[i64, i64]:\n"
            << "    _g := DropItem { id: 1 }\n"
            << "    defer:\n        ACC += 2\n"
            << "    if n < 0:\n        return Res.Err(-n)\n"
            << "    sub: Res[i64, i64] := if n == 0 then Res.Err(99) else Res.Ok(n)\n"
            << "    v := sub?\n"
            << "    Res.Ok(v + 1)\n";
        src << "func opt_chain(a: Opt[i64], b: Opt[i64]) -> Opt[i64]:\n"
            << "    x := a?\n"
            << "    y := b?\n"
            << "    Opt.Some(x + y)\n";
        src << "func main() -> i32:\n";
        src << "    var total: i64 = " << (rng() % 11) << "\n";

        const int nBlocks = 2 + static_cast<int>(rng() % 4);
        for (int b = 0; b < nBlocks; ++b) {
            const int kind = static_cast<int>(rng() % 5);
            if (kind == 0) {
                src << "    do:\n";
                src << "        x := Num { v: " << (1 + rng() % 10) << " }\n";
                src << "        y := Num { v: " << (1 + rng() % 10) << " }\n";
                src << "        z := -(x + y) - (x * y)\n";
                src << "        if z != x && z <= y:\n            total += get_out(&z)\n";
                src << "        var pr = Pair { a: 1, b: 2 }\n";
                src << "        pr[0] = pr[1] + 5\n";
                src << "        total += pr[0]\n";
            } else if (kind == 1) {
                const int arg = static_cast<int>(rng() % 5) - 2;
                src << "    do:\n";
                src << "        r := fallible(" << arg << ")\n";
                src << "        match r:\n            case Res.Ok(v): total += v\n            case Res.Err(e): total += e\n";
                src << "        o := opt_chain(Opt.Some(3), "
                    << ((rng() % 2 == 0) ? "Opt.Some(4)" : "Opt.None") << ")\n";
                src << "        match o:\n            case Opt.Some(v): total += v\n            case Opt.None: total += 1\n";
            } else if (kind == 2) {
                src << "    do:\n";
                src << "        var v: i64 = " << (1 + rng() % 9) << "\n";
                src << "        pb: *mut i64 := &mut v\n";
                src << "        pr: *i64 := pb\n";
                src << "        total += rd_ptr(pb) + rd_ptr(pr)\n";
                src << "        var arr = [1, 2, 3, 4]\n";
                src << "        sb: []mut i64 := arr[..]\n";
                src << "        sr: []i64 := sb\n";
                src << "        total += rd_slice(sb) + rd_slice(sr)\n";
            } else if (kind == 3) {
                src << "    do:\n";
                src << "        var buf: [4]i64 = [10, 20, 30, 40]\n";
                src << "        p0 := &mut buf[0]\n";
                src << "        p2 := p0.add(2)\n";
                src << "        p1 := p2.sub(1)\n";
                src << "        p3 := p1.offset(2)\n";
                src << "        total += *p0 + *p1 + *p2 + *p3\n";
                src << "        raw_s := slice_from_raw(p0, 4)\n";
                src << "        total += rd_slice(raw_s)\n";
                src << "        var bytes: [4]u8 = [65u8, 66u8, 67u8, 68u8]\n";
                src << "        var bytes2: [4]u8 = [0u8; 4]\n";
                src << "        mem_set(&mut bytes2[0], 65u8, 4)\n";
                src << "        mem_copy(&mut bytes2[0], &bytes[0], 4)\n";
                src << "        mem_move(&mut bytes2[1], &bytes2[0], 3)\n";
                src << "        s := str_from_raw(&bytes2[0], 4)\n";
                src << "        total += s.len\n";
            } else {
                src << "    do:\n";
                src << "        var slot = DropItem { id: 1 }\n";
                src << "        drop_in_place(&mut slot)\n";
                src << "        ptr_write(&mut slot, DropItem { id: 7 })\n";
                src << "        moved := ptr_read(&slot)\n";
                src << "        forget(slot)\n";
                src << "        total += moved.id\n";
                src << "        if total == -999999:\n            trap()\n";
            }
        }
        src << "    (total + ACC) as i32\n";

        const std::string prog = src.str();
        if ((iter % 20) == 0) {
            std::string formatted, fmtErr;
            if (!checkFormatIdempotentAndAstEqual(prog, formatted, fmtErr)) {
                STAG_CHECK(false);
                std::cerr << "Phase 10 fuzz formatter failed at iter " << iter << ": " << fmtErr
                          << "\nProgram:\n" << prog << "\n";
                return;
            }
        }
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::LlvmIr;
        opts.optLevel = ((iter % 2) == 0) ? OptLevel::O0 : OptLevel::O2;
        opts.debugInfo = ((iter % 3) == 0);
        opts.runtimeChecks = ((iter % 2) == 0);
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = driver.compileBuffer("<p10_fuzz>", prog, opts, ctx, sm, diags);
        if (!res.success || diags.hasErrors() || !res.module) {
            STAG_CHECK(false);
            std::cerr << "Phase 10 fuzz failed at iter " << iter << "\n"
                      << diags.renderToString(sm, false) << "\nProgram:\n"
                      << prog << "\n";
            return;
        }
    }
}

STAG_TEST(fuzz_phase11_use_and_embedded_kit) {
    // Fuzzes Phase 11 `use` syntax and all 11 embedded Standard Kit modules in randomized
    // combinations across -O0/-O2, -g, and --unchecked with mandatory LLVM IR verification.
    const int kIters = 150 * fuzzScale();
    std::mt19937_64 rng(0xB0C51111FEEDFACEULL);
    Driver driver;

    for (int iter = 0; iter < kIters; ++iter) {
        std::ostringstream src;
        src << "use kit.maybe (Maybe)\n";
        src << "use kit.outcome (Outcome)\n";
        src << "use kit.mem\n";
        src << "use kit.list (List)\n";
        src << "use kit.text (Text)\n";
        src << "use kit.table (Table)\n";
        src << "use kit.scribe (Scribe, Show, to_text, format_i64, format_hex)\n";
        src << "use kit.io (Console, File, file_exists)\n";
        src << "use kit.sys\n";
        src << "record Wrapped:\n    v: i64\n";
        src << "attach Wrapped : Drop:\n    func drop(mut self):\n        self.v = 0\n";
        src << "func try_kit(n: i64) -> Outcome[i64, i32]:\n"
            << "    r: Outcome[i64, i32] := if n < 0 then Outcome.Err(1i32) else Outcome.Ok(n)\n"
            << "    v := r?\n"
            << "    Outcome.Ok(v + 1)\n";
        src << "func main() -> i32:\n";
        src << "    var acc: i64 = " << (rng() % 17) << "\n";

        const int nBlocks = 2 + static_cast<int>(rng() % 4);
        for (int b = 0; b < nBlocks; ++b) {
            const int kind = static_cast<int>(rng() % 5);
            if (kind == 0) {
                src << "    do:\n";
                src << "        var xs = List[Wrapped].new()\n";
                src << "        xs.push(Wrapped { v: " << (1 + rng() % 10) << " })\n";
                src << "        xs.push(Wrapped { v: " << (1 + rng() % 10) << " })\n";
                src << "        for p in xs.iter():\n            acc += p.v\n";
                src << "        _ := xs.pop()\n";
            } else if (kind == 1) {
                src << "    do:\n";
                src << "        var s = Text.from_str(\"item_\")\n";
                src << "        s.write_i64(" << static_cast<int64_t>((rng() % 200) - 100) << ")\n";
                src << "        s.write_hex(" << (rng() % 4096) << "u64)\n";
                src << "        s2 := s + Text.from_str(\"!\")\n";
                src << "        if s2.starts_with(\"item_\"):\n            acc += s2.len()\n";
            } else if (kind == 2) {
                src << "    do:\n";
                src << "        var t = Table[Text, i64].new()\n";
                src << "        _ := t.set(Text.from_str(\"a\"), 10)\n";
                src << "        _ := t.set(Text.from_str(\"b\"), 20)\n";
                src << "        k := Text.from_str(\"a\")\n";
                src << "        if t.has(&k):\n            acc += *t.get(&k).unwrap()\n";
                src << "        _ := t.del(&k)\n";
            } else if (kind == 3) {
                src << "    do:\n";
                src << "        var a: i64 = 5\n";
                src << "        var b: i64 = 9\n";
                src << "        mem.swap(&mut a, &mut b)\n";
                src << "        r := try_kit(a - b)\n";
                src << "        acc += r.unwrap_or(0)\n";
                src << "        h := format_hex(acc as u64)\n";
                src << "        acc += h.len()\n";
            } else {
                src << "    do:\n";
                src << "        if sys.env_has(\"STAG_NONE\"):\n            Console.println(\"x\")\n";
                src << "        if file_exists(\"__nonexistent__.stag\"):\n            acc += 1\n";
                src << "        m: Maybe[Text] := Maybe.Some(format_i64(acc))\n";
                src << "        if m.is_some():\n            acc += 1\n";
            }
        }
        src << "    acc as i32\n";

        const std::string prog = src.str();
        if ((iter % 15) == 0) {
            std::string formatted, fmtErr;
            if (!checkFormatIdempotentAndAstEqual(prog, formatted, fmtErr)) {
                STAG_CHECK(false);
                std::cerr << "Phase 11 fuzz formatter failed at iter " << iter << ": " << fmtErr
                          << "\nProgram:\n" << prog << "\n";
                return;
            }
        }
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::LlvmIr;
        opts.optLevel = ((iter % 2) == 0) ? OptLevel::O0 : OptLevel::O2;
        opts.debugInfo = ((iter % 3) == 0);
        opts.runtimeChecks = ((iter % 2) == 0);
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = driver.compileBuffer("<p11_fuzz>", prog, opts, ctx, sm, diags);
        if (!res.success || diags.hasErrors() || !res.module) {
            STAG_CHECK(false);
            std::cerr << "Phase 11 fuzz failed at iter " << iter << "\n"
                      << diags.renderToString(sm, false) << "\nProgram:\n"
                      << prog << "\n";
            return;
        }
    }
}

STAG_TEST(fuzz_phase12_fstrings_cli_args_and_full_kit) {
    // Fuzzes Phase 12 features together: `f"..."` interpolation (primitives, floats, Text, Show),
    // `fn main(args: []str)`, `kit::math`, `kit::args`, `kit::path`, `kit::time`,
    // `List::sort_by`, `Table::iter`, `Text::split`/`trim`/`parse_i64`, across -O0/-O2, -g, --unchecked.
    const int kIters = 120 * fuzzScale();
    std::mt19937_64 rng(0xB0C51212ABCDEF01ULL);
    Driver driver;

    for (int iter = 0; iter < kIters; ++iter) {
        const bool mainWithArgs = ((iter % 2) == 0);
        std::ostringstream src;
        src << "use kit.list (List)\n";
        src << "use kit.text (Text)\n";
        src << "use kit.table (Table)\n";
        src << "use kit.scribe (Show)\n";
        src << "use kit.math\n";
        src << "use kit.args\n";
        src << "use kit.path\n";
        src << "use kit.time\n";
        src << "record Tag:\n    n: i64\n";
        src << "attach Tag : Show:\n    func show(in self, out: *mut Text):\n        out.push_i64(self.n)\n";
        src << "func cmp_i(a: *i64, b: *i64) -> i32 = if *a < *b then -1i32 elif *a > *b then 1i32 else 0i32\n";
        src << "func main(" << (mainWithArgs ? "argv: []str" : "") << ") -> i32:\n";
        src << "    var acc: i64 = " << (mainWithArgs ? "argv.len" : "args.count()") << "\n";

        const int nBlocks = 2 + static_cast<int>(rng() % 4);
        for (int b = 0; b < nBlocks; ++b) {
            const int kind = static_cast<int>(rng() % 4);
            if (kind == 0) {
                src << "    do:\n";
                src << "        t := Tag { n: " << (1 + rng() % 50) << " }\n";
                src << "        nm := Text.from_str(\"stag\")\n";
                src << "        s := f\"{{ok}} {nm} {t} {acc + 1} {1.25} {true}\"\n";
                src << "        parts := s.trim().split(32u8)\n";
                src << "        acc += parts.len() + nm.len()\n";
            } else if (kind == 1) {
                src << "    do:\n";
                src << "        var xs = List[i64].new()\n";
                src << "        xs.push(9)\n";
                src << "        xs.push(2)\n";
                src << "        xs.push(5)\n";
                src << "        xs.sort_by(cmp_i)\n";
                src << "        xs.reverse()\n";
                src << "        acc += *xs.first().unwrap()\n";
            } else if (kind == 2) {
                src << "    do:\n";
                src << "        var tbl = Table[i64, i64].new()\n";
                src << "        _ := tbl.set(1, 10)\n";
                src << "        _ := tbl.set(2, 20)\n";
                src << "        for e in tbl.iter():\n            acc += *e.key + *e.val\n";
            } else {
                src << "    do:\n";
                src << "        p := path.join(\"a/b\", \"c.stag\")\n";
                src << "        g := math.gcd_i64(24, 18) + math.round_f64(math.sqrt_f64(16.0)) as i64\n";
                src << "        tm := time.Timer.start()\n";
                src << "        if tm.elapsed_seconds() >= 0.0:\n            acc += p.len() + g\n";
            }
        }
        src << "    acc as i32\n";

        const std::string prog = src.str();
        if ((iter % 15) == 0) {
            std::string formatted, fmtErr;
            if (!checkFormatIdempotentAndAstEqual(prog, formatted, fmtErr)) {
                STAG_CHECK(false);
                std::cerr << "Phase 12 fuzz formatter failed at iter " << iter << ": " << fmtErr
                          << "\nProgram:\n" << prog << "\n";
                return;
            }
        }
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::LlvmIr;
        opts.optLevel = ((iter % 2) == 0) ? OptLevel::O0 : OptLevel::O2;
        opts.debugInfo = ((iter % 3) == 0);
        opts.runtimeChecks = ((iter % 2) == 0);
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = driver.compileBuffer("<p12_fuzz>", prog, opts, ctx, sm, diags);
        if (!res.success || diags.hasErrors() || !res.module) {
            STAG_CHECK(false);
            std::cerr << "Phase 12 fuzz failed at iter " << iter << "\n"
                      << diags.renderToString(sm, false) << "\nProgram:\n"
                      << prog << "\n";
            return;
        }
    }
}

STAG_TEST(fuzz_phase13_single_syntax_inline_methods_json_rand_and_tests) {
    // Fuzzes v0.13.2 unified indentation-based Stag syntax natively:
    // inline record/choice methods, attach Type : Trait, *T / *mut T / *p pointers,
    // var / := bindings, zero-turbofish [T] generics, borrowed *Choice pattern matching,
    // kit.check / kit.rand / kit.json, isolated `test "...":` runner codegen,
    // formatter idempotency, and strict rejection of removed legacy syntax (E1100/E1101).
    const int kIters = 120 * fuzzScale();
    std::mt19937_64 rng(0xB0C51313DEADBEEFULL);
    Driver driver;

    for (int iter = 0; iter < kIters; ++iter) {
        const int mode = iter % 3; // 0, 1 = native v0.13.2 (with/without fmt check), 2 = legacy rejection
        const bool testMode = ((iter % 2) == 0);
        std::ostringstream src;

        if (mode == 2) {
            const int legKind = static_cast<int>(rng() % 5);
            if (legKind == 0) {
                src << "#syntax modern\nfunc main() -> i32 = 0\n";
            } else if (legKind == 1) {
                src << "fn old_fn() -> i64 { let x = 1; x }\n";
            } else if (legKind == 2) {
                src << "record R { a: i64 }\non R { fn get(&self) -> i64 => self.a }\n";
            } else if (legKind == 3) {
                src << "func f(p: ^i64) -> i64 = p.^\n";
            } else {
                src << "func f() -> i64:\n    let x = 1\n    x\nend\n";
            }
            CompileOptions opts;
            opts.allowLegacyBlocks = true;
            opts.emit = EmitKind::LlvmIr;
            llvm::LLVMContext ctx;
            SourceManager sm;
            DiagnosticEngine diags;
            auto res = driver.compileBuffer("<p13_leg_reject>", src.str(), opts, ctx, sm, diags);
            STAG_CHECK(!res.success);
            STAG_CHECK(diags.hasErrors());
            bool sawCode = false;
            for (const auto &d : diags.diagnostics()) {
                if (d.code == "E1100" || d.code == "E1101") sawCode = true;
            }
            STAG_CHECK(sawCode);
            continue;
        }

        src << "use kit.check\n";
        src << "use kit.json\n";
        src << "use kit.list (List)\n";
        src << "use kit.maybe (Maybe)\n";
        src << "use kit.outcome (Outcome)\n";
        src << "use kit.rand (Rng)\n";
        src << "use kit.text (Text)\n\n";
        src << "trait Meas:\n    func val_of(in self) -> i64\n\n";
        src << "record Cell:\n    v: i64\n\n    func make(x: i64) -> Cell = Cell { v: x }\n    func bump(mut self, d: i64):\n        self.v += d\n\n";
        src << "attach Cell : Meas:\n    func val_of(in self) -> i64 = self.v\n\n";
        src << "choice Node:\n    Nil\n    Str(Text)\n    Pair { x: i64, y: i64 }\n\n";
        src << "    func score(in self) -> i64:\n"
            << "        match self:\n"
            << "            case Node.Nil: 0\n"
            << "            case Node.Str(s): s.len()\n"
            << "            case Node.Pair { x, y }: *x + *y\n\n";
        src << "func work() -> i64:\n"
            << "    var acc = " << (rng() % 17) << "\n";
        const int nBlocks = 2 + static_cast<int>(rng() % 3);
        for (int b = 0; b < nBlocks; ++b) {
            const int k = static_cast<int>(rng() % 4);
            if (k == 0) {
                src << "    do:\n"
                    << "        n := Node.Str(Text.from_str(\"abc\"))\n"
                    << "        var c = Cell.make(n.score())\n"
                    << "        c.bump(2)\n"
                    << "        f := func(z: i64) -> i64 = z + 1\n"
                    << "        acc += f(c.val_of())\n";
            } else if (k == 1) {
                src << "    do:\n"
                    << "        var r = Rng.from_seed(" << (1 + rng() % 1000) << "u64)\n"
                    << "        acc += r.range_i64(-10, 10)\n"
                    << "        var xs = List[i64].new()\n"
                    << "        for i in 0..4:\n"
                    << "            xs.push(i)\n"
                    << "        r.shuffle(&mut xs)\n"
                    << "        var texts = List[Text].new()\n"
                    << "        texts.push(Text.from_str(\"x\"))\n"
                    << "        var ptrs = List[*i64].new()\n"
                    << "        ptrs.push(&acc)\n"
                    << "        acc += xs.len() + texts.len() + (*ptrs[0] & 7)\n";
            } else if (k == 2) {
                src << "    do:\n"
                    << "        res := json.parse(\"{\\\"k\\\":[1,true,null,\\\"hi\\\"]}\")\n"
                    << "        match res:\n"
                    << "            case Outcome.Ok(doc):\n"
                    << "                s := doc.stringify()\n"
                    << "                acc += s.len()\n"
                    << "            case Outcome.Err(_): acc += 1\n";
            } else {
                src << "    do:\n"
                    << "        var i = 0\n"
                    << "        while i < 3:\n"
                    << "            acc += i\n"
                    << "            i += 1\n"
                    << "        loop:\n"
                    << "            if true then break\n"
                    << "        acc += match:\n"
                    << "            case acc > 0: 1\n"
                    << "            else: 2\n";
            }
        }
        src << "    acc\n\n";
        src << "test \"single_syntax_fuzz_test\":\n"
            << "    v := work()\n"
            << "    check.ok(v >= -1000000)\n";
        if (!testMode || (rng() % 2 == 0)) {
            src << "\nfunc main() -> i32 = work() as i32\n";
        }

        std::string prog = src.str();
        if (mode == 1) {
            std::string formatted, fmtErr;
            if (!checkFormatIdempotentAndAstEqual(prog, formatted, fmtErr)) {
                STAG_CHECK(false);
                std::cerr << "Phase 13 native formatSource failed at iter " << iter << ": "
                          << fmtErr << "\n";
                return;
            }
            prog = formatted;
        }

        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::LlvmIr;
        opts.testMode = testMode;
        opts.optLevel = ((iter % 2) == 0) ? OptLevel::O0 : OptLevel::O2;
        opts.debugInfo = ((iter % 3) == 0);
        opts.runtimeChecks = ((iter % 2) == 0);
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = driver.compileBuffer("<p13_fuzz>", prog, opts, ctx, sm, diags);
        if (!res.success || diags.hasErrors() || !res.module) {
            STAG_CHECK(false);
            std::cerr << "Phase 13 fuzz failed at iter " << iter << " (mode=" << mode
                      << ", testMode=" << testMode << ")\n"
                      << diags.renderToString(sm, false) << "\nProgram:\n"
                      << prog << "\n";
            return;
        }
    }
}

STAG_TEST(fuzz_phase14_zones_escape_separation_and_mem_analysis) {
    Driver driver;
    std::mt19937_64 rng(0xB014525DULL);
    const int iters = 200 * fuzzScale();

    for (int iter = 0; iter < iters; ++iter) {
        const int kind = static_cast<int>(rng() % 5);
        std::ostringstream src;
        bool expectError = false;
        std::string expectedCode;

        if (kind == 0) {
            // Valid nested zones + spill + Drop + symbolic slice split + parallel & sequential loops
            const int n1 = 1 + static_cast<int>(rng() % 32);
            const int n2 = (rng() % 2 == 0) ? (1 + static_cast<int>(rng() % 16)) : 1200;
            const int mid = 2 + static_cast<int>(rng() % 4);
            src << "record G:\n    v: i64\nattach G : Drop:\n    func drop(mut self):\n        pass\n\n"
                << "func work(a: []mut i64, b: []mut i64):\n"
                << "    for i in 0..a.len:\n        a[i] = a[i] + 1\n"
                << "    for j in 0..b.len:\n        b[j] = b[j] * 2\n\n"
                << "func main() -> i32:\n"
                << "    var arr: [8]i64 = [1, 2, 3, 4, 5, 6, 7, 8]\n"
                << "    mid := " << mid << "\n"
                << "    work(arr[0..mid], arr[mid..8])\n"
                << "    res := zone z1:\n"
                << "        _g := z1.new(G { v: " << n1 << " })\n"
                << "        s1 := z1.alloc[i64](" << n1 << ")\n"
                << "        s2 := z1.fill[i64](" << n2 << ", 3)\n"
                << "        s3 := z1.copy_slice(s1)\n"
                << "        var acc: i64 = s2[0] + s3[0]\n"
                << "        zone z2:\n"
                << "            p := z2.new(arr[0] + z1.used())\n"
                << "            acc += *p\n"
                << "        acc\n"
                << "    res as i32\n";
        } else if (kind == 1) {
            // Adversarial E4001: zone pointer escape
            expectError = true;
            expectedCode = "E4001";
            src << "func main() -> i32:\n"
                << "    var p: *i64 = null as *i64\n"
                << "    zone z:\n"
                << "        q := z.new(" << (rng() % 100) << ")\n"
                << "        p = q\n"
                << "    (*p) as i32\n";
        } else if (kind == 2) {
            // Adversarial E4001: interprocedural stack pointer escape without lifetimes
            expectError = true;
            expectedCode = "E4001";
            src << "func pick(c: bool, a: *i64, b: *i64) -> *i64 = if c then a else b\n"
                << "func bad() -> *i64:\n"
                << "    a := " << (rng() % 50) << "\n"
                << "    b := " << (rng() % 50) << "\n"
                << "    return pick(true, &a, &b)\n"
                << "func main() -> i32 = (*bad()) as i32\n";
        } else if (kind == 3) {
            // Adversarial E4004: overlapping slices or live mutable borrow conflict
            expectError = true;
            expectedCode = "E4004";
            if (rng() % 2 == 0) {
                const int lo = 1 + static_cast<int>(rng() % 3);
                src << "func f(a: []mut i64, b: []mut i64):\n    a[0] = b[0]\n"
                    << "func main() -> i32:\n"
                    << "    var arr: [8]i64 = [0; 8]\n"
                    << "    f(arr[0.." << (lo + 2) << "], arr[" << lo << "..8])\n"
                    << "    0i32\n";
            } else {
                src << "func main() -> i32:\n"
                    << "    var x = 1\n"
                    << "    r := &mut x\n"
                    << "    x = 2\n"
                    << "    (*r) as i32\n";
            }
        } else {
            // Valid non-lexical borrow release + pure/reduction/sequential loop mix
            src << "func pure_f(x: i64) -> i64 = x + " << (rng() % 17) << "\n"
                << "func add2(dst: *mut i64, a: *i64, b: *i64):\n    *dst = *a + *b\n"
                << "func main() -> i32:\n"
                << "    var x: i64 = 5\n"
                << "    r := &mut x\n"
                << "    *r += 3\n"
                << "    x += 2\n"
                << "    y := pure_f(x)\n"
                << "    var out: i64 = 0\n"
                << "    add2(&mut out, &x, &y)\n"
                << "    var sum: i64 = 0\n"
                << "    for i in 0..8:\n        sum += pure_f(i)\n"
                << "    (out + sum) as i32\n";
        }

        const std::string prog = src.str();
        if (!expectError && (iter % 4) == 0) {
            std::string formatted, fmtErr;
            if (!checkFormatIdempotentAndAstEqual(prog, formatted, fmtErr)) {
                STAG_CHECK(false);
                std::cerr << "Phase 14 fuzz formatter failed at iter " << iter << ": " << fmtErr
                          << "\n";
                return;
            }
        }

        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::LlvmIr;
        opts.optLevel = ((iter % 2) == 0) ? OptLevel::O0 : OptLevel::O2;
        opts.enableEmbeddedKit = false;
        opts.debugInfo = ((iter % 3) == 0);
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = driver.compileBuffer("<p14_fuzz>", prog, opts, ctx, sm, diags);
        if (expectError) {
            bool matched = false;
            for (const auto &d : diags.diagnostics()) {
                if (d.code == expectedCode) matched = true;
            }
            if (res.success || !matched) {
                STAG_CHECK(false);
                std::cerr << "Phase 14 fuzz expected " << expectedCode << " at iter " << iter
                          << "\nProgram:\n" << prog << "\n";
                return;
            }
        } else {
            if (!res.success || diags.hasErrors() || !res.module) {
                STAG_CHECK(false);
                std::cerr << "Phase 14 fuzz valid program failed at iter " << iter << "\n"
                          << diags.renderToString(sm, false) << "\nProgram:\n" << prog << "\n";
                return;
            }
        }
    }
}

STAG_TEST(fuzz_phase15_auto_parallel_codegen_and_soundness) {
    const uint32_t iters = static_cast<uint32_t>(40 * fuzzScale());
    std::mt19937_64 rng(0xB0C15F00ULL);
    Driver driver;

    static constexpr const char *kRedOps[] = {"+=", "*=", "&=", "|=", "^="};
    static constexpr const char *kIntTys[] = {"i64", "u64", "i32", "u32", "i16", "u8"};
    static constexpr hir::ParMode kModes[] = {
        hir::ParMode::Off,
        hir::ParMode::Auto,
        hir::ParMode::Force,
        hir::ParMode::Autotune,
    };

    for (uint32_t iter = 0; iter < iters; ++iter) {
        const uint32_t kind = iter % 5;
        const hir::ParMode mode = kModes[iter % 4];
        const int32_t threads = static_cast<int32_t>(rng() % 5); // 0=auto, 1..4
        std::ostringstream src;

        if (kind == 0) {
            // Randomized Independent map + thread-private zone
            const int64_t c1 = static_cast<int64_t>(1 + (rng() % 11));
            const int64_t c2 = static_cast<int64_t>(rng() % 29);
            src << "func par_map(dst: []mut i64, src: []i64):\n"
                << "    for i in 0..dst.len:\n"
                << "        dst[i] = zone z:\n"
                << "            p := z.new(src[i] * " << c1 << " + " << c2 << " + i)\n"
                << "            *p\n"
                << "func main() -> i32:\n"
                << "    var a: [16]i64 = [1; 16]\n"
                << "    var b: [16]i64 = [0; 16]\n"
                << "    par_map(b[..], a[..])\n"
                << "    b[0] as i32\n";
        } else if (kind == 1) {
            // Randomized multi-monoid integer reductions across signed/unsigned integer widths
            const char *ty1 = kIntTys[rng() % 6];
            const char *ty2 = kIntTys[rng() % 6];
            const char *op1 = kRedOps[rng() % 5];
            const char *op2 = kRedOps[rng() % 5];
            const bool incl = (rng() % 2) == 0;
            src << "func red_fn(n: i64) -> i64:\n"
                << "    var r1: " << ty1 << " = 1 as " << ty1 << "\n"
                << "    var r2: " << ty2 << " = 1 as " << ty2 << "\n"
                << "    var k: i64 = 0\n"
                << "    while k " << (incl ? "<=" : "<") << " n:\n"
                << "        r1 " << op1 << " ((k + 1) as " << ty1 << ")\n"
                << "        r2 " << op2 << " ((k + 3) as " << ty2 << ")\n"
                << "        k += 1\n"
                << "    (r1 as i64) ^ (r2 as i64)\n"
                << "func main() -> i32 = red_fn(" << (4 + (rng() % 32)) << ") as i32\n";
        } else if (kind == 2) {
            // Non-associative f32/f64 reduction MUST NEVER be outlined!
            const bool isF32 = (rng() % 2) == 0;
            const char *fty = isF32 ? "f32" : "f64";
            src << "func fp_red(n: i64) -> " << fty << ":\n"
                << "    var acc: " << fty << " = 0.0 as " << fty << "\n"
                << "    for i in 0..n:\n"
                << "        acc += (i as " << fty << ")\n"
                << "    acc\n"
                << "func main() -> i32 = (fp_red(32) as i32)\n";
        } else if (kind == 3) {
            // Nested loops: ONLY outermost may outline, inner MUST stay sequential inside worker!
            src << "func mat_work(out: []mut i64, m: i64):\n"
                << "    for i in 0..out.len:\n"
                << "        var acc: i64 = 0\n"
                << "        for j in 0..m:\n"
                << "            acc += (i + 1) * (j + 1)\n"
                << "        out[i] = acc\n"
                << "func main() -> i32:\n"
                << "    var buf: [16]i64 = [0; 16]\n"
                << "    mat_work(buf[..], " << (2 + (rng() % 8)) << ")\n"
                << "    buf[0] as i32\n";
        } else {
            // Loop-carried dependency + early continue in `for` + outer zone rejection
            src << "func mixed(dst: []mut i64, n: i64) -> i64:\n"
                << "    for i in 1..dst.len:\n"
                << "        dst[i] = dst[i] + dst[i - 1]\n"
                << "    var total: i64 = 0\n"
                << "    for i in 0..n:\n"
                << "        if (i & 1) == 0:\n"
                << "            continue\n"
                << "        total += i\n"
                << "    total\n"
                << "func main() -> i32:\n"
                << "    var arr: [16]i64 = [1; 16]\n"
                << "    mixed(arr[..], 16) as i32\n";
        }

        const std::string prog = src.str();
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::LlvmIr;
        opts.optLevel = ((iter % 2) == 0) ? OptLevel::O0 : OptLevel::O2;
        opts.debugInfo = ((iter % 3) == 0);
        opts.enableEmbeddedKit = false;
        opts.parMode = mode;
        opts.parThreads = threads;

        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = driver.compileBuffer("<p15_fuzz>", prog, opts, ctx, sm, diags);
        if (!res.success || diags.hasErrors() || !res.module) {
            STAG_CHECK(false);
            std::cerr << "Phase 15 fuzz failed at iter " << iter << "\n"
                      << diags.renderToString(sm, false) << "\nProgram:\n" << prog << "\n";
            return;
        }
        // Soundness invariant: fp_red (kind == 2) MUST NEVER be outlined in any ParMode!
        if (kind == 2) {
            STAG_CHECK(res.textOutput.find("__stag_par_worker_fp_red_") == std::string::npos);
        }
        // Soundness invariant: ParMode::Off MUST NEVER emit __stag_par_for!
        if (mode == hir::ParMode::Off) {
            STAG_CHECK(res.textOutput.find("__stag_par_for") == std::string::npos);
        }
    }
}

STAG_TEST(fuzz_phase16_adversarial_parallel_and_compiler_qa) {
    const uint32_t iters = static_cast<uint32_t>(60 * fuzzScale());
    std::mt19937_64 rng(0xB0C160AAULL);
    Driver driver;

    static constexpr const char *kIntTys[] = {"i64", "u64", "i32", "u32", "i16", "u8"};
    static constexpr hir::ParMode kModes[] = {
        hir::ParMode::Off,
        hir::ParMode::Auto,
        hir::ParMode::Force,
        hir::ParMode::Autotune,
    };

    for (uint32_t iter = 0; iter < iters; ++iter) {
        const uint32_t kind = iter % 6;
        const hir::ParMode mode = kModes[iter % 4];
        const int32_t threads = static_cast<int32_t>(rng() % 9); // 0=auto, 1..8
        std::ostringstream src;
        std::string mustNotOutlineFn;

        if (kind == 0) {
            // Randomized AoS + `for p in &mut` + pure helper `&mut ps[i]`
            const int64_t dt = static_cast<int64_t>(1 + (rng() % 9));
            src << "record Item:\n"
                << "    a: i64\n"
                << "    b: i64\n"
                << "func bump(it: *mut Item, k: i64):\n"
                << "    it.a += k\n"
                << "    it.b += it.a\n"
                << "func run_aos(var xs: []mut Item):\n"
                << "    for i in 0..xs.len:\n"
                << "        xs[i].a += i\n"
                << "    for p in &mut xs:\n"
                << "        p.b += 1\n"
                << "    for i in 0..xs.len:\n"
                << "        bump(&mut xs[i], " << dt << ")\n"
                << "func main() -> i32:\n"
                << "    var xs: [8]Item = [Item { a: 1, b: 2 }; 8]\n"
                << "    run_aos(xs[..])\n"
                << "    xs[0].b as i32\n";
        } else if (kind == 1) {
            // Randomized 2D row-major + interleaved strided writes + non-unit stride
            const int64_t stride = static_cast<int64_t>(2 + (rng() % 4));
            const int64_t mult = static_cast<int64_t>(2 + (rng() % 3));
            src << "func work2d(g: []mut i64, rows: i64, cols: i64, buf: []mut i64, n: i64) -> i64:\n"
                << "    for i in 0..rows:\n"
                << "        for j in 0..cols:\n"
                << "            g[i * cols + j] = i + j\n"
                << "    for i in 0..n:\n"
                << "        buf[" << mult << " * i] = i\n"
                << "        buf[" << mult << " * i + 1] = i + 1\n"
                << "    var k: i64 = 0\n"
                << "    var acc: i64 = 0\n"
                << "    while k < n:\n"
                << "        acc += buf[k]\n"
                << "        k += " << stride << "\n"
                << "    acc + k\n"
                << "func main() -> i32:\n"
                << "    var g: [16]i64 = [0; 16]\n"
                << "    var b: [32]i64 = [0; 32]\n"
                << "    work2d(g[..], 4, 4, b[..], 8) as i32\n";
        } else if (kind == 2) {
            // Randomized integer min/max + guided irregular inner break loop across all int widths
            const char *ty1 = kIntTys[rng() % 6];
            const char *ty2 = kIntTys[rng() % 6];
            src << "func irregular_mm(n: i64) -> i64:\n"
                << "    var lo: " << ty1 << " = 100 as " << ty1 << "\n"
                << "    var hi: " << ty2 << " = 0 as " << ty2 << "\n"
                << "    var cnt: i64 = 0\n"
                << "    for i in 2..n:\n"
                << "        var d: i64 = 2\n"
                << "        var ok = true\n"
                << "        while d * d <= i:\n"
                << "            if i % d == 0:\n"
                << "                ok = false\n"
                << "                break\n"
                << "            d += 1\n"
                << "        if ok:\n"
                << "            cnt += 1\n"
                << "            v1 := (i & 127) as " << ty1 << "\n"
                << "            v2 := (i & 127) as " << ty2 << "\n"
                << "            if v1 < lo:\n"
                << "                lo = v1\n"
                << "            hi = if v2 > hi then v2 else hi\n"
                << "    cnt + (lo as i64) + (hi as i64)\n"
                << "func main() -> i32 = irregular_mm(" << (16 + (rng() % 64)) << ") as i32\n";
        } else if (kind == 3) {
            // Adversarial trap 1: outer struct field mutation MUST NEVER be outlined!
            mustNotOutlineFn = "trap_field";
            src << "record Cell2:\n"
                << "    x: i64\n"
                << "func trap_field(n: i64) -> i64:\n"
                << "    var b = Cell2 { x: 0 }\n"
                << "    for i in 0..n:\n"
                << "        b.x = i\n"
                << "    b.x\n"
                << "func main() -> i32 = trap_field(32) as i32\n";
        } else if (kind == 4) {
            // Adversarial trap 2: local slice aliasing MUST NEVER be outlined!
            mustNotOutlineFn = "trap_alias";
            src << "func trap_alias() -> i64:\n"
                << "    var arr: [32]i64 = [1; 32]\n"
                << "    p := &mut arr[0]\n"
                << "    s1: []mut i64 := slice_from_raw(p, 32)\n"
                << "    s2: []i64 := slice_from_raw(p, 32)\n"
                << "    for i in 1..32:\n"
                << "        s1[i] = s2[i - 1] + 1\n"
                << "    arr[31]\n"
                << "func main() -> i32 = trap_alias() as i32\n";
        } else {
            // Adversarial trap 3: float min/max OR labeled outer break MUST NEVER be outlined!
            mustNotOutlineFn = "trap_seq";
            if (rng() % 2 == 0) {
                src << "func trap_seq(n: i64) -> f64:\n"
                    << "    var lo: f64 = 100.0\n"
                    << "    for i in 0..n:\n"
                    << "        v := i as f64\n"
                    << "        if v < lo:\n"
                    << "            lo = v\n"
                    << "    lo\n"
                    << "func main() -> i32 = trap_seq(32) as i32\n";
            } else {
                src << "func trap_seq(n: i64) -> i64:\n"
                    << "    var s: i64 = 0\n"
                    << "    @out: for i in 0..n:\n"
                    << "        for j in 0..4:\n"
                    << "            if i + j == 10:\n"
                    << "                break @out\n"
                    << "        s += i\n"
                    << "    s\n"
                    << "func main() -> i32 = trap_seq(32) as i32\n";
            }
        }

        const std::string prog = src.str();
        if ((iter % 6) == 0) {
            std::string formatted, fmtErr;
            if (!checkFormatIdempotentAndAstEqual(prog, formatted, fmtErr)) {
                STAG_CHECK(false);
                std::cerr << "Phase 16 fuzz formatter failed at iter " << iter << ": " << fmtErr
                          << "\n";
                return;
            }
        }

        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::LlvmIr;
        opts.optLevel = ((iter % 2) == 0) ? OptLevel::O0 : OptLevel::O2;
        opts.debugInfo = ((iter % 3) == 0);
        opts.enableEmbeddedKit = false;
        opts.parMode = mode;
        opts.parThreads = threads;

        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = driver.compileBuffer("<p16_fuzz>", prog, opts, ctx, sm, diags);
        if (!res.success || diags.hasErrors() || !res.module) {
            STAG_CHECK(false);
            std::cerr << "Phase 16 fuzz failed at iter " << iter << "\n"
                      << diags.renderToString(sm, false) << "\nProgram:\n" << prog << "\n";
            return;
        }
        if (!mustNotOutlineFn.empty()) {
            STAG_CHECK(res.textOutput.find("__stag_par_worker_" + mustNotOutlineFn + "_") ==
                      std::string::npos);
        }
        if (mode == hir::ParMode::Off) {
            STAG_CHECK(res.textOutput.find("__stag_par_for") == std::string::npos);
        }
    }
}

STAG_TEST(fuzz_phase17_tri_style_tuples_named_args_widening_and_recursion) {
    const uint32_t iters = static_cast<uint32_t>(40 * fuzzScale());
    std::mt19937_64 rng(0xB0C170FFULL);
    Driver driver;

    static constexpr BlockStylePolicy kStyles[] = {
        BlockStylePolicy::Indent,
        BlockStylePolicy::Braces,
        BlockStylePolicy::End,
    };
    static constexpr SemicolonPolicy kSemis[] = {
        SemicolonPolicy::Optional,
        SemicolonPolicy::Required,
        SemicolonPolicy::Forbidden,
    };

    for (uint32_t iter = 0; iter < iters; ++iter) {
        const int64_t c1 = static_cast<int64_t>(1 + (rng() % 50));
        const int64_t c2 = static_cast<int64_t>(1 + (rng() % 50));
        const int64_t c3 = static_cast<int64_t>(1 + (rng() % 9));
        const bool useBraces = ((iter % 3) == 1);
        const bool useEnd = ((iter % 3) == 2);

        std::ostringstream src;
        src << "choice Opt[T]:\n"
            << "    None\n"
            << "    Some(T)\n\n"
            << "func helper(a: i64, b: i64 = " << c2 << ", s: i64 = " << c3
            << ") -> (i64, (i64, i64))" << (useBraces ? " {\n" : ":\n")
            << "    end := (a + b) * s" << (useBraces ? ";\n" : "\n")
            << "    return (end, (a, b))" << (useBraces ? ";\n}\n\n" : (useEnd ? "\nend\n\n" : "\n\n"))
            << "func zfill(in z: zone, n: i64) -> []mut i64" << (useBraces ? " {\n" : ":\n")
            << "    xs := z.alloc[i64](n)" << (useBraces ? ";\n" : "\n")
            << "    var i: i64 = 0" << (useBraces ? ";\n" : "\n")
            << "    while i < n" << (useBraces ? " {\n" : ":\n")
            << "        xs[i] = i + " << c1 << (useBraces ? ";\n" : "\n")
            << "        i += 1" << (useBraces ? ";\n    }\n" : (useEnd ? "\n    end\n" : "\n"))
            << "    return xs" << (useBraces ? ";\n}\n\n" : (useEnd ? "\nend\n\n" : "\n\n"))
            << "func main() -> i32:\n"
            << "    (tot, (x, _)) := helper(s=" << c3 << ", a=" << c1 << ")\n"
            << "    w: i64 := (3i32 + 1i8) + 2u8\n"
            << "    o := Opt.Some(tot + x + w)\n"
            << "    po := &o\n"
            << "    v := match po:\n"
            << "        case Opt.Some(*n): n\n"
            << "        case Opt.None: 0\n"
            << "    zv := zone sc:\n"
            << "        arr := zfill(sc, 4)\n"
            << "        arr[3]\n"
            << "    (v + zv) as i32\n";

        const std::string prog = src.str();
        // 1. Format into randomized target style & semicolon policy and check idempotency
        FormatOptions fopt;
        fopt.blockStyle = kStyles[rng() % 3];
        fopt.semicolons = kSemis[rng() % 3];
        DiagnosticEngine df1, df2;
        const FormatResult r1 = formatSource(prog, "<p17_fuzz>", df1, fopt);
        if (!r1.success || df1.hasErrors()) {
            STAG_CHECK(false);
            std::cerr << "Phase 17 fuzz fmt1 failed at iter " << iter << "\n" << prog << "\n";
            return;
        }
        const FormatResult r2 = formatSource(r1.formatted, "<p17_fuzz>", df2, fopt);
        if (!r2.success || df2.hasErrors() || r2.formatted != r1.formatted) {
            STAG_CHECK(false);
            std::cerr << "Phase 17 fuzz fmt idempotency failed at iter " << iter << "\n";
            return;
        }

        // 2. Compile formatted output to LLVM IR + verifyModule
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::LlvmIr;
        opts.optLevel = ((iter % 2) == 0) ? OptLevel::O0 : OptLevel::O2;
        opts.debugInfo = ((iter % 3) == 0);
        opts.enableEmbeddedKit = false;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = driver.compileBuffer("<p17_fuzz>", r1.formatted, opts, ctx, sm, diags);
        if (!res.success || diags.hasErrors() || !res.module) {
            STAG_CHECK(false);
            std::cerr << "Phase 17 fuzz compile failed at iter " << iter << "\n"
                      << diags.renderToString(sm, false) << "\nProgram:\n" << r1.formatted << "\n";
            return;
        }
    }

    // 3. Adversarial deep-recursion fuzz (must NEVER crash; must emit clean E1099/E2195)
    for (uint32_t k = 0; k < 4; ++k) {
        std::string deep;
        if (k == 0) {
            deep = "func f() -> i64 = " + std::string(350, '(') + "1" + std::string(350, ')') + "\n";
        } else if (k == 1) {
            deep = "func f() -> i64 = " + std::string(350, '-') + "1\n";
        } else if (k == 2) {
            deep = "func f(p: " + std::string(350, '*') + "i64) -> i64 = 0\n";
        } else {
            deep = "func f() -> i64:\n    ";
            for (int i = 0; i < 300; ++i) deep += "do { ";
            deep += "1";
            for (int i = 0; i < 300; ++i) deep += " }";
            deep += "\n";
        }
        SourceManager sm;
        DiagnosticEngine diags;
        const FileId fid = sm.addBuffer("<deep>", deep);
        Lexer lex(fid, sm.getFile(fid)->content, diags);
        auto toks = lex.tokenize();
        Parser parser(toks, diags, 0, true);
        (void)parser.parseProgram();
        STAG_CHECK(diags.hasErrors());
    }
}

STAG_TEST(fuzz_phase18_smart_parallelizer_and_soundness_traps) {
    const uint32_t iters = static_cast<uint32_t>(50 * fuzzScale());
    std::mt19937_64 rng(0xB0C180EEULL);
    Driver driver;

    static constexpr hir::ParMode kModes[] = {
        hir::ParMode::Off,
        hir::ParMode::Auto,
        hir::ParMode::Force,
        hir::ParMode::Autotune,
    };

    for (uint32_t iter = 0; iter < iters; ++iter) {
        const uint32_t kind = iter % 6;
        const hir::ParMode mode = kModes[iter % 4];
        const int32_t threads = static_cast<int32_t>(rng() % 9);
        std::ostringstream src;
        std::string mustNotOutlineFn;

        if (kind == 0) {
            // 3D flattened tensor + local affine temporaries + 2D RGBA
            const int64_t d = static_cast<int64_t>(2 + (rng() % 4));
            const int64_t r = static_cast<int64_t>(2 + (rng() % 6));
            const int64_t c = static_cast<int64_t>(2 + (rng() % 8));
            src << "func work3d(vol: []mut i64, rgba: []mut i64, d: i64, r: i64, c: i64):\n"
                << "    for i in 0..d:\n"
                << "        plane := i * r * c\n"
                << "        for j in 0..r:\n"
                << "            row := plane + j * c\n"
                << "            for k in 0..c:\n"
                << "                vol[row + k] = i + j + k\n"
                << "    for i in 0..r:\n"
                << "        for j in 0..c:\n"
                << "            b := (i * c + j) * 4\n"
                << "            rgba[b] = i\n"
                << "            rgba[b + 1] = j\n"
                << "            rgba[b + 2] = i ^ j\n"
                << "            rgba[b + 3] = 255\n"
                << "func main() -> i32:\n"
                << "    var v: [256]i64 = [0; 256]\n"
                << "    var rgba: [256]i64 = [0; 256]\n"
                << "    work3d(v[..], rgba[..], " << d << ", " << r << ", " << c << ")\n"
                << "    v[0] as i32\n";
        } else if (kind == 1) {
            // Countdown loop + typed i32/u64 counters + signed -= + boolean monoids
            const int64_t step = static_cast<int64_t>(1 + (rng() % 4));
            const int64_t n = static_cast<int64_t>(16 + (rng() % 64));
            src << "func cd_red(xs: []i64, dst: []mut i64, n: i64) -> i64:\n"
                << "    var net: i64 = 5000\n"
                << "    var hit: bool = false\n"
                << "    var ok: bool = true\n"
                << "    var i: i64 = n - 1\n"
                << "    while i >= 0:\n"
                << "        dst[i] = xs[i] + 1\n"
                << "        net -= xs[i]\n"
                << "        if xs[i] == 7:\n"
                << "            hit = true\n"
                << "        if xs[i] < 0:\n"
                << "            ok = false\n"
                << "        i -= " << step << "\n"
                << "    var k: i32 = 0i32\n"
                << "    var ks: i64 = 0\n"
                << "    while " << static_cast<int32_t>(n) << "i32 > k:\n"
                << "        ks = ks + dst[k as i64]\n"
                << "        k += 1i32\n"
                << "    net + ks + (if hit then 1 else 0) + (if ok then 2 else 0)\n"
                << "func main() -> i32:\n"
                << "    var xs: [128]i64 = [3; 128]\n"
                << "    var ds: [128]i64 = [0; 128]\n"
                << "    cd_red(xs[..], ds[..], " << n << ") as i32\n";
        } else if (kind == 2) {
            // Disjoint sub-slices + symbolic split slices + field-sensitive AoS
            src << "record Body:\n"
                << "    vx: i64\n"
                << "    mass: i64\n"
                << "func bump_row(r: []mut i64):\n"
                << "    for j in 0..r.len:\n"
                << "        r[j] += 1\n"
                << "func run_slices(g: []mut i64, rows: i64, cols: i64, ps: []mut Body):\n"
                << "    for i in 0..rows:\n"
                << "        bump_row(g[i * cols .. (i + 1) * cols])\n"
                << "    mid := (rows * cols) / 2\n"
                << "    l := g[0..mid]\n"
                << "    r := g[mid..g.len]\n"
                << "    for i in 0..mid:\n"
                << "        l[i] = r[mid - 1 - i]\n"
                << "    n := ps.len\n"
                << "    for i in 0..n:\n"
                << "        ps[i].vx += ps[(i + 1) % n].mass\n"
                << "func main() -> i32:\n"
                << "    var g: [64]i64 = [1; 64]\n"
                << "    var ps: [16]Body = [Body { vx: 1, mass: 2 }; 16]\n"
                << "    run_slices(g[..], 4, 8, ps[..])\n"
                << "    ps[0].vx as i32\n";
        } else if (kind == 3) {
            // 2D collapsed rectangular grid with reductions
            const int64_t r = static_cast<int64_t>(2 + (rng() % 8));
            const int64_t c = static_cast<int64_t>(8 + (rng() % 32));
            src << "func rect2d(g: []mut i64) -> i64:\n"
                << "    var acc: i64 = 0\n"
                << "    var mx: i64 = 0\n"
                << "    for i in 0.." << r << ":\n"
                << "        for j in 0.." << c << ":\n"
                << "            v := i * 100 + j\n"
                << "            g[i * " << c << " + j] = v\n"
                << "            acc += v\n"
                << "            if v > mx:\n"
                << "                mx = v\n"
                << "    acc + mx\n"
                << "func main() -> i32:\n"
                << "    var g: [512]i64 = [0; 512]\n"
                << "    rect2d(g[..]) as i32\n";
        } else if (kind == 4) {
            // Soundness trap: in-place 2D transpose MUST NEVER outline!
            mustNotOutlineFn = "trap_tr";
            src << "func trap_tr(a: *mut [8][8]i64):\n"
                << "    for i in 0..8:\n"
                << "        for j in 0..8:\n"
                << "            a[j][i] = a[i][j]\n"
                << "func main() -> i32:\n"
                << "    var m: [8][8]i64 = [[0; 8]; 8]\n"
                << "    trap_tr(&mut m)\n"
                << "    0i32\n";
        } else {
            // Soundness trap: inner slice alias OR in-place reverse MUST NEVER outline!
            mustNotOutlineFn = "trap_race";
            if ((rng() % 2) == 0) {
                src << "func trap_race(xs: []mut i64):\n"
                    << "    for i in 0..xs.len:\n"
                    << "        s := xs[..]\n"
                    << "        s[0] = i\n";
            } else {
                src << "func trap_race(xs: []mut i64):\n"
                    << "    n := xs.len\n"
                    << "    for i in 0..n:\n"
                    << "        xs[n - 1 - i] = xs[i]\n";
            }
            src << "func main() -> i32:\n"
                << "    var xs: [16]i64 = [0; 16]\n"
                << "    trap_race(xs[..])\n"
                << "    0i32\n";
        }

        const std::string prog = src.str();
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::LlvmIr;
        opts.optLevel = ((iter % 2) == 0) ? OptLevel::O0 : OptLevel::O2;
        opts.debugInfo = ((iter % 3) == 0);
        opts.enableEmbeddedKit = false;
        opts.parMode = mode;
        opts.parThreads = threads;

        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = driver.compileBuffer("<p18_fuzz>", prog, opts, ctx, sm, diags);
        if (!res.success || diags.hasErrors() || !res.module) {
            STAG_CHECK(false);
            std::cerr << "Phase 18 fuzz failed at iter " << iter << "\n"
                      << diags.renderToString(sm, false) << "\nProgram:\n" << prog << "\n";
            return;
        }
        if (!mustNotOutlineFn.empty()) {
            STAG_CHECK(res.textOutput.find("__stag_par_worker_" + mustNotOutlineFn + "_") ==
                      std::string::npos);
        }
        if (mode == hir::ParMode::Off) {
            STAG_CHECK(res.textOutput.find("__stag_par_for") == std::string::npos);
        }
    }
}

STAG_TEST(fuzz_lowlevel_synthesizer_and_formatter_oracle) {
    std::mt19937_64 rng(0x57A610C0DEULL);
    Driver driver;
    const int iters = 100 * fuzzScale();

    int parseCleanCount = 0;
    int lowLevelCleanCount = 0;

    for (int iter = 0; iter < iters; ++iter) {
        std::vector<uint8_t> bytes(96);
        bytes[0] = 0x01;
        for (size_t i = 1; i < bytes.size(); ++i) {
            bytes[i] = static_cast<uint8_t>(rng() & 0xFFU);
        }
        const std::string src = stag::fuzz::synthesizeStagProgram(bytes.data(), bytes.size());

        // Check whether synthesized program parses cleanly (synthesizer also injects intentional
        // error edges when genErrorEdge triggers).
        SourceManager pSm;
        DiagnosticEngine pDiags;
        const FileId pFid = pSm.addBuffer("<ll_synth_parse.stag>", src);
        auto pToks = Lexer(pFid, pSm.getFile(pFid)->content, pDiags).tokenize();
        if (!pDiags.hasErrors()) {
            (void)Parser(std::move(pToks), pDiags, 0, true).parseProgram();
        }
        if (!pDiags.hasErrors()) {
            ++parseCleanCount;
            if (src.find("ll_vm") != std::string::npos || src.find("ll_simd") != std::string::npos ||
                src.find("ll_bits") != std::string::npos || src.find("ll_tail") != std::string::npos ||
                src.find("ll_atomics") != std::string::npos) {
                ++lowLevelCleanCount;
            }
            // 1. Formatter round-trip & idempotence across all 3 block styles
            DiagnosticEngine fd1;
            FormatOptions fOpts;
            const int st = iter % 3;
            fOpts.blockStyle = (st == 0)   ? BlockStylePolicy::Indent
                               : (st == 1) ? BlockStylePolicy::Braces
                                           : BlockStylePolicy::End;
            const FormatResult fr1 = formatSource(src, "<ll_synth.stag>", fd1, fOpts);
            if (!fr1.success || fd1.hasErrors()) {
                STAG_CHECK(false);
                std::cerr << "Low-level synth format pass 1 failed at iter " << iter << "\n"
                          << fd1.renderToString(pSm, false) << "\n" << src << "\n";
                return;
            }
            DiagnosticEngine fd2;
            const FormatResult fr2 = formatSource(fr1.formatted, "<ll_synth2.stag>", fd2, fOpts);
            if (!fr2.success || fd2.hasErrors() || fr2.formatted != fr1.formatted) {
                STAG_CHECK(false);
                std::cerr << "Low-level synth format idempotence failed at iter " << iter << "\n"
                          << "--- Pass 1 ---\n" << fr1.formatted << "\n--- Pass 2 ---\n"
                          << fr2.formatted << "\n";
                return;
            }
        }

        // 2. Full compiler pipeline verification (O0 & O2, allowUnsafeLowLevel=true, zero ICEs)
        for (OptLevel opt : {OptLevel::O0, OptLevel::O2}) {
            CompileOptions opts;
            opts.allowLegacyBlocks = true;
            opts.emit = EmitKind::LlvmIr;
            opts.optLevel = opt;
            opts.allowUnsafeLowLevel = true;
            opts.verifyOnly = true;
            opts.enableEmbeddedKit = (src.find("use ") != std::string::npos);

            llvm::LLVMContext ctx;
            SourceManager sm;
            DiagnosticEngine diags;
            (void)driver.compileBuffer("<ll_synth>", src, opts, ctx, sm, diags);
            if (hasInternalCompilerError(diags)) {
                STAG_CHECK(false);
                std::cerr << "Low-level synth ICE at iter " << iter << "\n"
                          << diags.renderToString(sm, false) << "\nProgram:\n" << src << "\n";
                return;
            }
        }
    }
    STAG_CHECK_MSG(parseCleanCount >= iters / 4,
                   "parseCleanCount=" + std::to_string(parseCleanCount));
    STAG_CHECK_MSG(lowLevelCleanCount >= iters / 8,
                   "lowLevelCleanCount=" + std::to_string(lowLevelCleanCount));
}

STAG_TEST(fuzz_z3_formal_memory_verifier_stress) {
    if (!findZ3Executable().has_value()) {
        return;
    }
    std::mt19937_64 rng(0x57A623F002ULL);
    Driver driver;
    const int iters = 24 * fuzzScale();

    for (int iter = 0; iter < iters; ++iter) {
        const int64_t arrN = 4 + static_cast<int64_t>(rng() % 13);   // 4..16
        const int64_t maskPow = 1 + static_cast<int64_t>(rng() % 3); // 1..3 -> mask 1, 3, 7
        const int64_t mask = (1LL << maskPow) - 1;
        const int64_t stride = (iter % 2 == 0) ? 2 : 1;
        const int64_t safeIdx = static_cast<int64_t>(rng() % static_cast<uint64_t>(arrN));
        const int64_t splitPt = 1 + static_cast<int64_t>(rng() % static_cast<uint64_t>(arrN - 2));
        const int64_t modDiv = 1 + static_cast<int64_t>(rng() % static_cast<uint64_t>(arrN));
        const bool injectBug = ((iter % 3) == 2);
        const int bugKind = (iter / 3) % 6;

        std::ostringstream src;
        src << "func helper_disjoint(a: []mut i64, b: []mut i64) -> i64:\n"
            << "    var acc: i64 = 0\n"
            << "    for i in 0..a.len:\n"
            << "        a[i] += 1\n"
            << "        acc += a[i]\n"
            << "    for j in 0..b.len:\n"
            << "        b[j] += 2\n"
            << "        acc += b[j]\n"
            << "    return acc\n\n"
            << "func work(s: []i64, x: i64, p: *i64) -> i64:\n";

        std::string expectedCode;
        if (!injectBug) {
            src << "    var sum: i64 = 0\n"
                << "    if p != null:\n"
                << "        sum += *p\n"
                << "    var tbl: [" << (mask + 1) << "]i64 = [0; " << (mask + 1) << "]\n"
                << "    sum += tbl[x & " << mask << "]\n"
                << "    if x >= 0 && s.len >= " << modDiv << ":\n"
                << "        sum += s[x % " << modDiv << "]\n"
                << "    var arr: [" << arrN << "]i64 = [0; " << arrN << "]\n"
                << "    var idx_tbl: [2]i64 = [" << safeIdx << ", 0]\n"
                << "    sum += arr[idx_tbl[0]]\n"
                << "    var i: i64 = 0\n"
                << "    while i < " << arrN << ":\n"
                << "        sum += arr[i]\n"
                << "        i += " << stride << "\n"
                << "    sum += helper_disjoint(arr[0.." << splitPt << "], arr[" << splitPt
                << ".." << arrN << "])\n"
                << "    zone z:\n"
                << "        zb := z.alloc[i64](" << arrN << ")\n"
                << "        zb[0] = " << safeIdx << "\n"
                << "        sum += arr[zb[0]]\n"
                << "    return sum\n";
        } else if (bugKind == 0) {
            expectedCode = "E4014"; // Negative dividend in signed `%` without `x >= 0`!
            src << "    if s.len >= " << modDiv << ":\n"
                << "        return s[x % " << modDiv << "]\n"
                << "    return 0\n";
        } else if (bugKind == 1) {
            expectedCode = "E4013"; // Unguarded null deref
            src << "    return *p\n";
        } else if (bugKind == 2) {
            expectedCode = "E4014"; // Array-stored out-of-bounds index via Theory of Arrays!
            src << "    var arr: [" << arrN << "]i64 = [0; " << arrN << "]\n"
                << "    var bad: [2]i64 = [" << arrN << ", 0]\n"
                << "    return arr[bad[0]]\n";
        } else if (bugKind == 3) {
            expectedCode = "E4015"; // Overlapping mutable sub-slices
            src << "    var arr: [" << arrN << "]i64 = [0; " << arrN << "]\n"
                << "    return helper_disjoint(arr[0.." << (splitPt + 1) << "], arr[" << splitPt
                << ".." << arrN << "])\n";
        } else if (bugKind == 4) {
            expectedCode = "E4017"; // Shift amount out of range
            src << "    return x << " << (64 + (iter % 17)) << "\n";
        } else {
            expectedCode = "E4012"; // Zone escape
            src << "    var leaked: *mut i64 = null\n"
                << "    zone z:\n"
                << "        leaked = z.new(x)\n"
                << "    if leaked != null:\n"
                << "        return *leaked\n"
                << "    return 0\n";
        }
        src << "func main() -> i32:\n    0i32\n";

        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.verifyMemoryZ3 = true;
        opts.emit = EmitKind::Mem;
        opts.z3TimeoutMs = 1500U;
        opts.enableEmbeddedKit = false;

        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        CompileResult res = driver.compileBuffer("<z3_fuzz.stag>", src.str(), opts, ctx, sm, diags);

        if (hasInternalCompilerError(diags)) {
            STAG_CHECK(false);
            std::cerr << "Z3 fuzzer ICE at iter " << iter << "\n"
                      << diags.renderToString(sm, false) << "\n";
            return;
        }
        for (const auto &d : diags.diagnostics()) {
            if (d.code == "E4011" || d.code == "E4018") {
                STAG_CHECK(false);
                std::cerr << "Z3 fuzzer timeout/unknown (" << d.code << ") at iter " << iter
                          << ": " << d.message << "\nProgram:\n"
                          << src.str() << "\n";
                return;
            }
        }
        if (!injectBug) {
            if (!res.success || diags.hasErrors()) {
                STAG_CHECK(false);
                std::cerr << "Z3 fuzzer false positive on safe program iter " << iter << ":\n"
                          << diags.renderToString(sm, false) << "\nProgram:\n"
                          << src.str() << "\n";
                return;
            }
        } else {
            bool sawExpected = false;
            for (const auto &d : diags.diagnostics()) {
                if (d.code == expectedCode) sawExpected = true;
            }
            if (!sawExpected) {
                STAG_CHECK(false);
                std::cerr << "Z3 fuzzer missed injected bug " << expectedCode << " at iter " << iter
                          << " (bugKind=" << bugKind << "):\n"
                          << diags.renderToString(sm, false) << "\nProgram:\n"
                          << src.str() << "\n";
                return;
            }
        }
    }
}

STAG_TEST(fuzz_unsafe_lowlevel_heavy_permutations) {
    std::mt19937_64 rng(0x57A6075AFEULL);
    Driver driver;
    const int iters = 36 * fuzzScale();

    for (int iter = 0; iter < iters; ++iter) {
        const int lanesChoice = iter % 3;
        const int lanes = (lanesChoice == 0) ? 2 : ((lanesChoice == 1) ? 4 : 8);
        const char *elemTy = ((iter % 4) == 0) ? "i32" : (((iter % 4) == 1) ? "i64" : "f32");
        const bool isFloat = (std::string(elemTy) == "f32");
        const int64_t c0 = 1 + static_cast<int64_t>(rng() % 9);
        const int64_t c1 = 1 + static_cast<int64_t>(rng() % 9);
        const uint64_t rotK = 1ULL + (rng() % 31ULL);

        std::ostringstream src;
        src << "func tail_step(n: i64, acc: i64) -> i64:\n"
            << "    if n <= 0:\n"
            << "        return acc\n"
            << "    @musttail return tail_step(n - 1, acc + n)\n\n"
            << "func noalias_add(@noalias dst: *mut i64, @restrict src: *i64):\n"
            << "    assume(dst != null)\n"
            << "    assume(src != null)\n"
            << "    *dst = *dst + *src\n\n"
            << "func main() -> i32:\n"
            << "    var buf: [16]" << elemTy << " = [" << (isFloat ? "1.0f32" : (std::string("1") + elemTy))
            << "; 16]\n"
            << "    a := simd_splat[vec[" << lanes << "]" << elemTy << "]("
            << (isFloat ? (std::to_string(c0) + ".0f32") : (std::to_string(c0) + elemTy)) << ")\n"
            << "    b := simd_load_unaligned[vec[" << lanes << "]" << elemTy << "](&buf[0])\n"
            << "    c := a + b\n"
            << "    simd_store_unaligned(&mut buf[0], c)\n"
            << "    var s_red: i64 = 0\n";
        if (!isFloat) {
            src << "    s_red = simd_reduce_add(c) as i64\n";
        } else {
            src << "    s_red = simd_reduce_add(c) as i64\n";
        }
        src << "    x: u64 := " << (0x10203040ULL + static_cast<uint64_t>(c1)) << "u64\n"
            << "    y: u64 := bit_rotl(bit_bswap(x), " << rotK << "u32) ^ bit_popcnt(x) as u64\n"
            << "    var cell: i64 = " << c0 << "\n"
            << "    var other: i64 = " << c1 << "\n"
            << "    noalias_add(&mut cell, &other)\n"
            << "    _ := atomic_fetch_add(&mut cell, 1)\n"
            << "    _ := atomic_load_acquire(&cell)\n"
            << "    ptr_write_volatile(&mut other, ct_select(y > 0u64, cell, other))\n"
            << "    v := ptr_read_volatile(&other)\n"
            << "    var pc: i64 = 0\n"
            << "    var acc: i64 = s_red + v + tail_step(4, 0)\n"
            << "    dispatch pc in [@s0, @s1]:\n"
            << "        @s0:\n"
            << "            acc += 1\n"
            << "            jump 1\n"
            << "        @s1:\n"
            << "            break\n"
            << "    mem_zero_secure(&mut cell as *mut u8, 8)\n"
            << "    if black_box(acc) != 0:\n"
            << "        return 0i32\n"
            << "    0i32\n";

        const std::string prog = src.str();

        // 1. Must compile cleanly under `--unsafe` across O0 and O2 with zero ICEs!
        for (OptLevel opt : {OptLevel::O0, OptLevel::O2}) {
            CompileOptions opts;
            opts.allowLegacyBlocks = true;
            opts.emit = EmitKind::LlvmIr;
            opts.optLevel = opt;
            opts.allowUnsafeLowLevel = true;
            opts.verifyOnly = true;
            opts.enableEmbeddedKit = false;
            llvm::LLVMContext ctx;
            SourceManager sm;
            DiagnosticEngine diags;
            auto res = driver.compileBuffer("<unsafe_fuzz.stag>", prog, opts, ctx, sm, diags);
            if (!res.success || diags.hasErrors() || hasInternalCompilerError(diags)) {
                STAG_CHECK(false);
                std::cerr << "Unsafe fuzzer failed at iter " << iter << ":\n"
                          << diags.renderToString(sm, false) << "\nProgram:\n"
                          << prog << "\n";
                return;
            }
        }

        // 2. Periodically verify gate rejection: WITHOUT `--unsafe` -> E7001, WITH Z3 + `--unsafe` -> no ICE/E4011
        if ((iter % 6) == 0) {
            CompileOptions noUnsafe;
            noUnsafe.allowLegacyBlocks = true;
            noUnsafe.emit = EmitKind::LlvmIr;
            noUnsafe.allowUnsafeLowLevel = false;
            noUnsafe.verifyOnly = true;
            noUnsafe.enableEmbeddedKit = false;
            llvm::LLVMContext ctx1;
            SourceManager sm1;
            DiagnosticEngine d1;
            (void)driver.compileBuffer("<unsafe_gate.stag>", prog, noUnsafe, ctx1, sm1, d1);
            bool sawE7001 = false;
            for (const auto &d : d1.diagnostics()) {
                if (d.code == "E7001") sawE7001 = true;
            }
            STAG_CHECK(sawE7001);

            if (findZ3Executable().has_value()) {
                CompileOptions both;
                both.allowLegacyBlocks = true;
                both.emit = EmitKind::Mem;
                both.allowUnsafeLowLevel = true;
                both.verifyMemoryZ3 = true;
                both.z3FallbackSzsm = ((iter % 12) == 0);
                both.enableEmbeddedKit = false;
                llvm::LLVMContext ctx2;
                SourceManager sm2;
                DiagnosticEngine d2;
                (void)driver.compileBuffer("<unsafe_z3_unified.stag>", prog, both, ctx2, sm2, d2);
                STAG_CHECK(!hasInternalCompilerError(d2));
                bool sawE4011 = false;
                for (const auto &d : d2.diagnostics()) {
                    if (d.code == "E4011") sawE4011 = true;
                }
                STAG_CHECK(!sawE4011);
            }
        }
    }
}

STAG_TEST(fuzz_z3_contracts_trusted_critical_and_shapes) {
    if (!findZ3Executable().has_value()) {
        return;
    }
    const int kIters = 18 * fuzzScale();
    std::mt19937_64 rng(0x57A9C0DEC001CAFEULL);
    Driver driver;

    for (int iter = 0; iter < kIters; ++iter) {
        const int64_t arrLen = 2 + static_cast<int64_t>(rng() % 5);
        const int64_t nLim = 1 + static_cast<int64_t>(rng() % 8);
        const bool useTrustedBlock = (rng() % 2 == 0);
        const bool useCriticalBlock = (rng() % 2 == 0);

        std::ostringstream src;
        src << "record Node {\n"
            << "    v: i64\n"
            << "    next: *mut Node\n"
            << "}\n\n"
            << "@requires(n > 0)\n"
            << "@ensures(result >= 0 && result < n)\n"
            << "func bound_idx(x: i64, n: i64) -> i64 {\n"
            << "    if x < 0 {\n"
            << "        return 0\n"
            << "    }\n"
            << "    if x >= n {\n"
            << "        return n - 1\n"
            << "    }\n"
            << "    return x\n"
            << "}\n\n"
            << "@critical\n"
            << "func crit_sum(s: []i64) -> i64 {\n"
            << "    var unused_pad: i64 = s.len\n"
            << "    var i: i64 = 0\n"
            << "    var acc: i64 = 0\n"
            << "    @invariant(i >= 0 && i <= s.len)\n"
            << "    @decreases(s.len - i)\n"
            << "    while i < s.len {\n"
            << "        acc = acc + s[i]\n"
            << "        i = i + 1\n"
            << "    }\n"
            << "    return acc\n"
            << "}\n\n"
            << "func main() -> i32 {\n"
            << "    a: [" << arrLen << "]i64 := [";
        for (int64_t k = 0; k < arrLen; ++k) {
            if (k > 0) src << ", ";
            src << (k + 1);
        }
        src << "]\n"
            << "    var flags: [2]bool = [false, true]\n"
            << "    flags[0] = true\n"
            << "    idx := bound_idx(" << nLim << ", " << arrLen << ")\n"
            << "    var out: i64 = crit_sum(a[..]) + a[idx]\n"
            << "    zone z {\n"
            << "        n1 := z.new(Node { v: " << nLim << ", next: null })\n"
            << "        n2 := z.new(Node { v: " << (nLim + 1) << ", next: n1 })\n"
            << "        var cur: *mut Node = n2\n"
            << "        while cur != null {\n"
            << "            out = out + cur.v\n"
            << "            cur = cur.next\n"
            << "        }\n"
            << "    }\n";
        if (useCriticalBlock) {
            src << "    @critical {\n"
                << "        var hold: i64 = out\n"
                << "        out = hold + 1\n"
                << "    }\n";
        }
        if (useTrustedBlock) {
            src << "    @trusted {\n"
                << "        if flags[0] {\n"
                << "            out = out + a[0]\n"
                << "        }\n"
                << "    }\n";
        }
        src << "    (out - out) as i32\n"
            << "}\n";

        const std::string prog = src.str();

        // 1. Formatter idempotency & AST invariance check
        if ((iter % 3) == 0) {
            std::string formatted, fmtErr;
            if (!checkFormatIdempotentAndAstEqual(prog, formatted, fmtErr)) {
                STAG_CHECK(false);
                std::cerr << "Z3 v3 fuzz formatter failed at iter " << iter << ": " << fmtErr
                          << "\n" << prog << "\n";
                return;
            }
        }

        // 2. Z3 formal verification + termination + -O3 IR verification
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::LlvmIr;
        opts.optLevel = OptLevel::O3;
        opts.verifyMemoryZ3 = true;
        opts.z3ProveTermination = true;
        opts.warningsAsErrors = true;
        opts.verifyOnly = true;
        opts.enableEmbeddedKit = false;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = driver.compileBuffer("<z3_v3_fuzz.stag>", prog, opts, ctx, sm, diags);
        if (!res.success || diags.hasErrors() || hasInternalCompilerError(diags)) {
            STAG_CHECK(false);
            std::cerr << "Z3 v3 fuzz failed at iter " << iter << ":\n"
                      << diags.renderToString(sm, false) << "\nProgram:\n" << prog << "\n";
            return;
        }
    }
}

int main() {
    return stag::test::runAllTests();
}
