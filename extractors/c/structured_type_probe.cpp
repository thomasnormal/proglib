// Parser-native Clang QualType projection for the C envelope.
//
// The probe walks Clang's QualType tree and emits Clang node identities for
// declarations and expressions. The Python extractor runs this plugin with
// the JSON AST in one invocation, then canonicalizes the shared node IDs.
// Source ranges remain provenance only. No type spelling is parsed in either
// layer.
#include "clang/AST/ASTConsumer.h"
#include "clang/AST/Expr.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/RecordLayout.h"
#include "clang/AST/Type.h"
#include "clang/Basic/TargetInfo.h"
#include "clang/Basic/Version.h"
#include "clang/Frontend/CompilerInstance.h"
#include "clang/Frontend/FrontendPluginRegistry.h"
#include "clang/Basic/SourceManager.h"
#include "clang/Lex/Lexer.h"
#include "llvm/Config/llvm-config.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/raw_ostream.h"

#include <optional>
#include <algorithm>
#include <cstdint>
#include <iomanip>
#include <sstream>
#include <string>
#include <vector>

#if CLANG_VERSION_MAJOR != 21 || CLANG_VERSION_MINOR != 1 || CLANG_VERSION_PATCHLEVEL != 8
#error "structured type probe supports only Clang 21.1.8"
#endif
#if LLVM_VERSION_MAJOR != 21 || LLVM_VERSION_MINOR != 1 || LLVM_VERSION_PATCH != 8
#error "structured type probe supports only LLVM 21.1.8"
#endif

namespace {

using Json = llvm::json::Value;

std::string nodeId(const void *node);

std::string accessName(clang::AccessSpecifier access) {
  switch (access) {
  case clang::AS_public: return "public";
  case clang::AS_protected: return "protected";
  case clang::AS_private: return "private";
  case clang::AS_none: return "none";
  }
  return "unknown";
}

std::optional<Json> boundExprJson(const clang::Expr *expression,
                                  const clang::SourceManager &sources) {
  if (!expression) return std::nullopt;
  const auto begin = sources.getExpansionLoc(expression->getBeginLoc());
  const auto end = clang::Lexer::getLocForEndOfToken(
      sources.getExpansionLoc(expression->getEndLoc()), 0, sources,
      clang::LangOptions());
  auto span = llvm::json::Object{
      {"line", static_cast<int64_t>(sources.getSpellingLineNumber(begin))},
      {"offset", static_cast<int64_t>(sources.isWrittenInMainFile(begin) ?
                                         sources.getFileOffset(begin) : 0)},
      {"end_line", static_cast<int64_t>(sources.getSpellingLineNumber(end.isValid() ? end : begin))},
      {"end_offset", static_cast<int64_t>(end.isValid() && sources.isWrittenInMainFile(end) ?
                                             sources.getFileOffset(end) : 0)}};
  const auto type = expression->getType().getAsString();
  if (const auto *literal = llvm::dyn_cast<clang::IntegerLiteral>(expression)) {
    llvm::SmallString<32> value;
    literal->getValue().toString(value, 10, false, false);
    return llvm::json::Object{{"kind", "IntegerLiteral"},
                              {"expr_id", nodeId(expression)},
                              {"value", value.str().str()}, {"type", type},
                              {"span", std::move(span)}};
  }
  if (const auto *ref = llvm::dyn_cast<clang::DeclRefExpr>(expression)) {
    return llvm::json::Object{{"kind", "DeclRefExpr"},
                              {"expr_id", nodeId(expression)},
                              {"decl_id", nodeId(ref->getDecl())},
                              {"name", ref->getDecl()->getNameAsString()},
                              {"decl_kind", ref->getDecl()->getDeclKindName()},
                              {"type", type}, {"span", std::move(span)}};
  }
  if (const auto *binary = llvm::dyn_cast<clang::BinaryOperator>(expression)) {
    auto lhs = boundExprJson(binary->getLHS(), sources);
    auto rhs = boundExprJson(binary->getRHS(), sources);
    if (!lhs || !rhs) return std::nullopt;
    return llvm::json::Object{{"kind", "BinaryOperator"},
                              {"expr_id", nodeId(expression)},
                              {"op", binary->getOpcodeStr().str()},
                              {"lhs", std::move(*lhs)}, {"rhs", std::move(*rhs)},
                              {"type", type}, {"span", std::move(span)}};
  }
  if (const auto *conditional = llvm::dyn_cast<clang::ConditionalOperator>(expression)) {
    auto cond = boundExprJson(conditional->getCond(), sources);
    auto thenBranch = boundExprJson(conditional->getTrueExpr(), sources);
    auto elseBranch = boundExprJson(conditional->getFalseExpr(), sources);
    if (!cond || !thenBranch || !elseBranch) return std::nullopt;
    return llvm::json::Object{{"kind", "ConditionalOperator"},
                              {"expr_id", nodeId(expression)},
                              {"cond", std::move(*cond)},
                              {"then", std::move(*thenBranch)},
                              {"else", std::move(*elseBranch)},
                              {"type", type}, {"span", std::move(span)}};
  }
  if (const auto *unary = llvm::dyn_cast<clang::UnaryOperator>(expression)) {
    auto sub = boundExprJson(unary->getSubExpr(), sources);
    if (!sub) return std::nullopt;
    return llvm::json::Object{{"kind", "UnaryOperator"},
                              {"expr_id", nodeId(expression)},
                              {"op", clang::UnaryOperator::getOpcodeStr(unary->getOpcode()).str()},
                              {"postfix", unary->isPostfix()}, {"sub", std::move(*sub)},
                              {"type", type}, {"span", std::move(span)}};
  }
  if (const auto *paren = llvm::dyn_cast<clang::ParenExpr>(expression)) {
    auto sub = boundExprJson(paren->getSubExpr(), sources);
    if (!sub) return std::nullopt;
    return llvm::json::Object{{"kind", "ParenExpr"}, {"expr_id", nodeId(expression)},
                              {"sub", std::move(*sub)}, {"type", type},
                              {"span", std::move(span)}};
  }
  if (const auto *member = llvm::dyn_cast<clang::MemberExpr>(expression)) {
    auto base = boundExprJson(member->getBase(), sources);
    if (!base) return std::nullopt;
    llvm::json::Object result{{"kind", "MemberExpr"},
                              {"expr_id", nodeId(expression)},
                              {"member", member->getMemberNameInfo().getName().getAsString()},
                              {"arrow", member->isArrow()},
                              {"member_decl_id", nodeId(member->getMemberDecl())},
                              {"record_decl_id", nodeId(llvm::dyn_cast<clang::RecordDecl>(member->getMemberDecl()->getDeclContext()))},
                              {"base", std::move(*base)},
                              {"type", type}, {"span", std::move(span)}};
    return Json(std::move(result));
  }
  if (const auto *cast = llvm::dyn_cast<clang::ImplicitCastExpr>(expression)) {
    auto sub = boundExprJson(cast->getSubExpr(), sources);
    if (!sub) return std::nullopt;
    return llvm::json::Object{{"kind", "ImplicitCastExpr"},
                              {"expr_id", nodeId(expression)},
                              {"cast", cast->getCastKindName()}, {"sub", std::move(*sub)},
                              {"type", type}, {"span", std::move(span)}};
  }
  if (const auto *cast = llvm::dyn_cast<clang::CStyleCastExpr>(expression)) {
    auto sub = boundExprJson(cast->getSubExpr(), sources);
    if (!sub) return std::nullopt;
    llvm::json::Object result{{"kind", "CStyleCastExpr"},
                              {"expr_id", nodeId(expression)},
                              {"cast", cast->getCastKindName()}, {"sub", std::move(*sub)},
                              {"type", type}, {"span", std::move(span)}};
    // Keep the target integer conversion parser-native.  The bound evaluator
    // must apply the cast before using the value, and cannot infer signedness
    // from a displayed type spelling.
    if (const auto *builtin = cast->getType().getCanonicalType()->getAs<clang::BuiltinType>()) {
      switch (builtin->getKind()) {
      case clang::BuiltinType::SChar:
        result["cast_signed"] = 1;
        result["cast_bits"] = 8;
        break;
      case clang::BuiltinType::UChar:
        result["cast_signed"] = 0;
        result["cast_bits"] = 8;
        break;
      case clang::BuiltinType::Short:
        result["cast_signed"] = 1;
        result["cast_bits"] = 16;
        break;
      case clang::BuiltinType::UShort:
        result["cast_signed"] = 0;
        result["cast_bits"] = 16;
        break;
      case clang::BuiltinType::Int:
        result["cast_signed"] = 1;
        result["cast_bits"] = 32;
        break;
      case clang::BuiltinType::UInt:
        result["cast_signed"] = 0;
        result["cast_bits"] = 32;
        break;
      default:
        break;
      }
    }
    return Json(std::move(result));
  }
  return std::nullopt;
}

void collectVariableArrays(clang::QualType type,
                           std::vector<const clang::VariableArrayType *> &result) {
  if (type.isNull()) return;
  type = type.getCanonicalType();
  if (const auto *array = llvm::dyn_cast<clang::VariableArrayType>(type.getTypePtrOrNull())) {
    result.push_back(array);
    collectVariableArrays(array->getElementType(), result);
    return;
  }
  // A fixed outer array can contain a variably modified pointer or array
  // element.  Walk the complete parser type graph so `sizeof(int (*[2])[n])`
  // retains the nested bound expression as well.
  if (const auto *array = llvm::dyn_cast<clang::ArrayType>(type.getTypePtrOrNull())) {
    collectVariableArrays(array->getElementType(), result);
    return;
  }
  if (const auto *pointer = llvm::dyn_cast<clang::PointerType>(type.getTypePtrOrNull())) {
    collectVariableArrays(pointer->getPointeeType(), result);
    return;
  }
  if (const auto *paren = llvm::dyn_cast<clang::ParenType>(type.getTypePtrOrNull()))
    collectVariableArrays(paren->getInnerType(), result);
}

const clang::VarDecl *lvalueObject(const clang::Expr *expression) {
  if (!expression) return nullptr;
  expression = expression->IgnoreParenImpCasts();
  if (const auto *ref = llvm::dyn_cast<clang::DeclRefExpr>(expression))
    return llvm::dyn_cast<clang::VarDecl>(ref->getDecl());
  if (const auto *subscript = llvm::dyn_cast<clang::ArraySubscriptExpr>(expression))
    return lvalueObject(subscript->getBase());
  if (const auto *member = llvm::dyn_cast<clang::MemberExpr>(expression))
    return lvalueObject(member->getBase());
  if (const auto *unary = llvm::dyn_cast<clang::UnaryOperator>(expression))
    if (unary->getOpcode() == clang::UO_Deref)
      return lvalueObject(unary->getSubExpr());
  return nullptr;
}

void appendWriter(std::vector<const clang::VarDecl *> &writers,
                  const clang::VarDecl *writer) {
  if (writer && std::find(writers.begin(), writers.end(), writer) == writers.end())
    writers.push_back(writer);
}

bool containsDerefLvalue(const clang::Expr *expression) {
  if (!expression) return false;
  expression = expression->IgnoreParenImpCasts();
  if (const auto *unary = llvm::dyn_cast<clang::UnaryOperator>(expression))
    if (unary->getOpcode() == clang::UO_Deref) return true;
  if (const auto *subscript = llvm::dyn_cast<clang::ArraySubscriptExpr>(expression))
    return containsDerefLvalue(subscript->getBase());
  if (const auto *member = llvm::dyn_cast<clang::MemberExpr>(expression))
    return containsDerefLvalue(member->getBase());
  return false;
}

void collectBoundWriters(const clang::Expr *expression,
                         std::vector<const clang::VarDecl *> &writers,
                         bool &unresolvedDeref) {
  if (!expression) return;
  expression = expression->IgnoreParenImpCasts();
  if (const auto *unary = llvm::dyn_cast<clang::UnaryOperator>(expression)) {
    if (unary->isIncrementDecrementOp()) {
      unresolvedDeref = unresolvedDeref || containsDerefLvalue(unary->getSubExpr());
      appendWriter(writers, lvalueObject(unary->getSubExpr()));
    }
  }
  if (const auto *compound = llvm::dyn_cast<clang::CompoundAssignOperator>(expression)) {
    unresolvedDeref = unresolvedDeref || containsDerefLvalue(compound->getLHS());
    appendWriter(writers, lvalueObject(compound->getLHS()));
  }
  if (const auto *binary = llvm::dyn_cast<clang::BinaryOperator>(expression)) {
    if (binary->isAssignmentOp()) {
      unresolvedDeref = unresolvedDeref || containsDerefLvalue(binary->getLHS());
      appendWriter(writers, lvalueObject(binary->getLHS()));
    }
  }
  for (const clang::Stmt *child : expression->children())
    if (const auto *childExpr = llvm::dyn_cast_or_null<clang::Expr>(child))
      collectBoundWriters(childExpr, writers, unresolvedDeref);
}

class BoundReader : public clang::RecursiveASTVisitor<BoundReader> {
public:
  explicit BoundReader(const clang::VarDecl *target) : target(target) {}
  bool VisitDeclRefExpr(clang::DeclRefExpr *ref) {
    found = found || ref->getDecl() == target;
    return true;
  }
  const clang::VarDecl *target;
  bool found = false;
};

bool boundReads(const clang::Expr *expression, const clang::VarDecl *target) {
  BoundReader reader(target);
  reader.TraverseStmt(const_cast<clang::Expr *>(expression));
  return reader.found;
}

bool boundOrderConflict(const std::vector<const clang::Expr *> &bounds) {
  for (size_t left = 0; left < bounds.size(); ++left) {
    std::vector<const clang::VarDecl *> writers;
    bool unresolvedDeref = false;
    collectBoundWriters(bounds[left], writers, unresolvedDeref);
    if (unresolvedDeref) return true;
    for (const auto *writer : writers) {
      for (size_t right = 0; right < bounds.size(); ++right) {
        if (left == right) continue;
        std::vector<const clang::VarDecl *> rightWriters;
        bool rightUnresolvedDeref = false;
        collectBoundWriters(bounds[right], rightWriters, rightUnresolvedDeref);
        if (rightUnresolvedDeref) return true;
        if (boundReads(bounds[right], writer) ||
            std::find(rightWriters.begin(), rightWriters.end(), writer) != rightWriters.end())
          return true;
      }
    }
  }
  return false;
}

// Traversal stops at the first variable bound, including bounds in nested
// casts where the whole operand can still have a fixed-size type.
class FixedSizeOperand : public clang::RecursiveASTVisitor<FixedSizeOperand> {
public:
  bool VisitExpr(clang::Expr *expr) {
    return !expr->getType()->isVariablyModifiedType();
  }

  bool VisitTypeLoc(clang::TypeLoc location) {
    return !location.getType()->isVariablyModifiedType();
  }
};

std::string nodeId(const void *node) {
  std::ostringstream text;
  text << "0x" << std::hex << reinterpret_cast<uintptr_t>(node);
  return text.str();
}

std::optional<int64_t> sourceOffset(const clang::Decl *decl,
                                    const clang::SourceManager &sources) {
  if (!decl) return std::nullopt;
  const auto location = sources.getExpansionLoc(decl->getBeginLoc());
  if (location.isInvalid() || !location.isFileID() ||
      sources.isInSystemHeader(location))
    return std::nullopt;
  return static_cast<int64_t>(sources.getFileOffset(location));
}

std::optional<int64_t> sourceOffset(const clang::Expr *expr,
                                    const clang::SourceManager &sources) {
  if (!expr) return std::nullopt;
  auto spelling = expr->getExprLoc();
  if (spelling.isInvalid())
    spelling = expr->getSourceRange().getBegin();
  const auto location = sources.getExpansionLoc(spelling);
  if (location.isInvalid() || !location.isFileID() ||
      sources.isInSystemHeader(location))
    return std::nullopt;
  return static_cast<int64_t>(sources.getFileOffset(location));
}

std::optional<int64_t> sourceEndOffset(const clang::Expr *expr,
                                       const clang::SourceManager &sources) {
  if (!expr) return std::nullopt;
  auto spelling = expr->getEndLoc();
  if (spelling.isInvalid())
    spelling = expr->getSourceRange().getEnd();
  const auto location = sources.getExpansionLoc(spelling);
  if (location.isInvalid() || !location.isFileID() ||
      sources.isInSystemHeader(location))
    return std::nullopt;
  return static_cast<int64_t>(sources.getFileOffset(location));
}

std::optional<Json> typeTree(clang::QualType qualified,
                             const clang::ASTContext &context,
                             unsigned depth);

std::optional<Json> declarationType(const clang::Decl *decl,
                                    const clang::ASTContext &context) {
  if (!decl) return std::nullopt;
  return llvm::json::Object{{"id", nodeId(decl)},
                            {"kind", decl->getDeclKindName()}};
}

std::optional<Json> unqualifiedType(clang::QualType unqualified,
                                    const clang::ASTContext &context,
                                    unsigned depth) {
  const clang::Type *type = unqualified.getTypePtrOrNull();
  if (!type) return std::nullopt;
  // Clang keeps source array/function types in an adjusted wrapper while
  // exposing the ABI-facing child type.  Observe that child directly so the
  // evaluator can classify the declaration without parsing a spelling.
  if (const auto *adjusted = llvm::dyn_cast<clang::AdjustedType>(type))
    return typeTree(adjusted->getAdjustedType(), context, depth + 1);
  if (const auto *paren = llvm::dyn_cast<clang::ParenType>(type))
    return typeTree(paren->getInnerType(), context, depth + 1);
  if (const auto *elaborated = llvm::dyn_cast<clang::ElaboratedType>(type))
    return typeTree(elaborated->getNamedType(), context, depth + 1);
  if (const auto *typeofExpr = llvm::dyn_cast<clang::TypeOfExprType>(type))
    return typeTree(typeofExpr->getUnderlyingExpr()->getType(), context, depth + 1);
  if (const auto *typeofType = llvm::dyn_cast<clang::TypeOfType>(type))
    return typeTree(typeofType->getUnmodifiedType(), context, depth + 1);
  if (const auto *builtin = llvm::dyn_cast<clang::BuiltinType>(type)) {
    if (builtin->getKind() == clang::BuiltinType::BuiltinFn)
      return llvm::json::Object{{"kind", "builtin_function"}};
    std::optional<std::string> name;
    switch (builtin->getKind()) {
    case clang::BuiltinType::Void: name = "void"; break;
    case clang::BuiltinType::Bool: name = "_Bool"; break;
    case clang::BuiltinType::Char_S:
    case clang::BuiltinType::Char_U: name = "char"; break;
    case clang::BuiltinType::SChar: name = "signed char"; break;
    case clang::BuiltinType::UChar: name = "unsigned char"; break;
    case clang::BuiltinType::Short: name = "short"; break;
    case clang::BuiltinType::UShort: name = "unsigned short"; break;
    case clang::BuiltinType::Int: name = "int"; break;
    case clang::BuiltinType::UInt: name = "unsigned int"; break;
    case clang::BuiltinType::Long: name = "long"; break;
    case clang::BuiltinType::ULong: name = "unsigned long"; break;
    case clang::BuiltinType::LongLong: name = "long long"; break;
    case clang::BuiltinType::ULongLong: name = "unsigned long long"; break;
    case clang::BuiltinType::Float: name = "float"; break;
    case clang::BuiltinType::Double: name = "double"; break;
    case clang::BuiltinType::LongDouble: name = "long double"; break;
    case clang::BuiltinType::WChar_S: name = "wchar_t"; break;
    case clang::BuiltinType::WChar_U: name = "wchar_t"; break;
    case clang::BuiltinType::Int128: name = "__int128"; break;
    case clang::BuiltinType::UInt128: name = "unsigned __int128"; break;
    default: break;
    }
    if (!name) return std::nullopt;
    return llvm::json::Object{
        {"kind", "builtin"},
        {"name", *name}};
  }
  if (const auto *pointer = llvm::dyn_cast<clang::PointerType>(type)) {
    auto pointee = typeTree(pointer->getPointeeType(), context, depth + 1);
    if (!pointee) return std::nullopt;
    return llvm::json::Object{{"kind", "pointer"},
                              {"pointee", std::move(*pointee)}};
  }
  if (const auto *reference = llvm::dyn_cast<clang::LValueReferenceType>(type)) {
    auto referent = typeTree(reference->getPointeeType(), context, depth + 1);
    if (!referent) return std::nullopt;
    return llvm::json::Object{{"kind", "lvalue_reference"},
                              {"referent", std::move(*referent)}};
  }
  if (const auto *reference = llvm::dyn_cast<clang::RValueReferenceType>(type)) {
    auto referent = typeTree(reference->getPointeeType(), context, depth + 1);
    if (!referent) return std::nullopt;
    return llvm::json::Object{{"kind", "rvalue_reference"},
                              {"referent", std::move(*referent)}};
  }
  if (const auto *array = llvm::dyn_cast<clang::ConstantArrayType>(type)) {
    auto element = typeTree(array->getElementType(), context, depth + 1);
    if (!element) return std::nullopt;
    return llvm::json::Object{{"kind", "array"},
                              {"element", std::move(*element)},
                              {"extent", static_cast<int64_t>(array->getSize().getZExtValue())}};
  }
  if (const auto *array = llvm::dyn_cast<clang::IncompleteArrayType>(type)) {
    auto element = typeTree(array->getElementType(), context, depth + 1);
    if (!element) return std::nullopt;
    return llvm::json::Object{{"kind", "array"},
                              {"element", std::move(*element)}, {"extent", nullptr}};
  }
  if (const auto *array = llvm::dyn_cast<clang::VariableArrayType>(type)) {
    auto element = typeTree(array->getElementType(), context, depth + 1);
    if (!element) return std::nullopt;
    return llvm::json::Object{{"kind", "array"},
                              {"element", std::move(*element)},
                              {"extent", nullptr}};
  }
  if (const auto *array = llvm::dyn_cast<clang::DependentSizedArrayType>(type)) {
    auto element = typeTree(array->getElementType(), context, depth + 1);
    if (!element) return std::nullopt;
    return llvm::json::Object{{"kind", "array"},
                              {"element", std::move(*element)},
                              {"extent", nullptr}};
  }
  if (const auto *function = llvm::dyn_cast<clang::FunctionProtoType>(type)) {
    // C's ordinary calling convention and parameter ABI are represented by
    // the function node itself. Exotic C++ method/exception/effect metadata
    // remains an explicit refusal below.
    auto result = typeTree(function->getReturnType(), context, depth + 1);
    if (!result) return std::nullopt;
    llvm::json::Array parameters;
    for (const clang::QualType parameter : function->param_types()) {
      auto item = typeTree(parameter, context, depth + 1);
      if (!item) return std::nullopt;
      parameters.push_back(std::move(*item));
    }
    return llvm::json::Object{{"kind", "function"},
                              {"result", std::move(*result)},
                              {"parameters", std::move(parameters)},
                              {"variadic", function->isVariadic()}};
  }
  if (const auto *function = llvm::dyn_cast<clang::FunctionNoProtoType>(type)) {
    // C17 6.7.6.3 permits an old-style function type with no prototype.
    // Preserve the parser node as a function with an empty parameter list.
    auto result = typeTree(function->getReturnType(), context, depth + 1);
    if (!result) return std::nullopt;
    return llvm::json::Object{{"kind", "function"},
                              {"result", std::move(*result)},
                              {"parameters", llvm::json::Array{}},
                              {"variadic", false}};
  }
  if (const auto *record = llvm::dyn_cast<clang::RecordType>(type)) {
    auto declaration = declarationType(record->getDecl(), context);
    if (!declaration) return std::nullopt;
    return llvm::json::Object{{"kind", "record"},
                              {"declaration", std::move(*declaration)}};
  }
  if (const auto *enumeration = llvm::dyn_cast<clang::EnumType>(type)) {
    auto declaration = declarationType(enumeration->getDecl(), context);
    if (!declaration) return std::nullopt;
    auto underlying = typeTree(enumeration->getDecl()->getIntegerType(), context, depth + 1);
    if (!underlying) return std::nullopt;
    return llvm::json::Object{{"kind", "enumeration"},
                              {"declaration", std::move(*declaration)},
                              {"underlying", std::move(*underlying)}};
  }
  if (const auto *alias = llvm::dyn_cast<clang::TypedefType>(type)) {
    // A use-site QualType must expose the parser-resolved representation to
    // scalar operations. The typedef declaration identity remains present on
    // its own Decl observation, so resolving this node does not use spelling.
    return typeTree(alias->getDecl()->getUnderlyingType(), context, depth + 1);
  }
  return llvm::json::Object{
      {"kind", "unsupported"},
      {"reason", ("unrepresented Clang QualType class " +
                   std::string(type->getTypeClassName()))}};
}

std::optional<Json> typeTree(clang::QualType qualified,
                             const clang::ASTContext &context,
                             unsigned depth) {
  if (qualified.isNull())
    return llvm::json::Object{{"kind", "unsupported"},
                              {"reason", "null Clang QualType"}};
  if (depth > 128)
    return llvm::json::Object{{"kind", "unsupported"},
                              {"reason", "Clang QualType recursion limit"}};
  const auto qualifiers = qualified.getLocalQualifiers();
  if (qualifiers.hasAddressSpace())
    return llvm::json::Object{{"kind", "unsupported"},
                              {"reason", "Clang QualType has unsupported qualifiers"}};
  auto body = unqualifiedType(qualified.getLocalUnqualifiedType(), context, depth);
  if (!body)
    return llvm::json::Object{{"kind", "unsupported"},
                              {"reason", "Clang QualType projection failed"}};
  if (qualifiers.hasConst() || qualifiers.hasVolatile()) {
    body = llvm::json::Object{{"kind", "qualified"},
                               {"const", qualifiers.hasConst()},
                               {"volatile", qualifiers.hasVolatile()},
                               {"base", std::move(*body)}};
  }
  if (qualifiers.hasRestrict())
    return llvm::json::Object{{"kind", "restrict"}, {"base", std::move(*body)}};
  return body;
}

bool hasDependentLayout(clang::QualType qualified) {
  if (qualified.isNull()) return true;
  const auto canonical = qualified.getCanonicalType();
  if (canonical->isDependentType() || canonical->isInstantiationDependentType())
    return true;
  if (const auto *record = canonical->getAs<clang::RecordType>())
    return record->getDecl()->isDependentType();
  if (const auto *pointer = canonical->getAs<clang::PointerType>())
    return hasDependentLayout(pointer->getPointeeType());
  return false;
}

class Visitor : public clang::RecursiveASTVisitor<Visitor> {
public:
  llvm::json::Array rows;
  const clang::ASTContext *context = nullptr;
  std::vector<const clang::Expr *> parameterBounds;

  // Keep the AST traversal in step with the record-layout probe.  A
  // dependent template pattern has no record layout, but an implicitly
  // instantiated body can expose a concrete one that the extractor needs.
  bool shouldVisitTemplateInstantiations() const { return true; }

  // Array and aggregate initialization contains parser-owned
  // ImplicitValueInitExpr nodes.  They are part of Clang's AST and carry the
  // element QualType needed to preserve positional zero-initialization.
  bool shouldVisitImplicitCode() const { return true; }

  bool VisitFunctionDecl(clang::FunctionDecl *decl) {
    // C17 §6.9.1p10 bounds are ordered only within one function's parameter
    // list. Never carry a writer/reader pair across function declarations.
    parameterBounds.clear();
    return true;
  }

  bool VisitStmt(clang::Stmt *stmt) {
    // DesignatedInitUpdateExpr is a parser-owned expression that appears in
    // Clang's JSON semantic InitListExpr form, but is not always dispatched
    // through VisitExpr by RecursiveASTVisitor.  Observe it at the generic
    // statement hook so its node identity and QualType are retained.
    if (const auto *update = llvm::dyn_cast<clang::DesignatedInitUpdateExpr>(stmt)) {
      auto offset = sourceOffset(update, context->getSourceManager());
      auto endOffset = sourceEndOffset(update, context->getSourceManager());
      auto tree = typeTree(update->getType(), *context, 0);
      if (tree) {
        rows.push_back(llvm::json::Object{
            {"kind", "StructuredExprType"}, {"expr_id", nodeId(update)},
            {"offset", offset.value_or(0)}, {"end_offset", endOffset.value_or(0)},
            {"expr_kind", update->getStmtClassName()}, {"type", std::move(*tree)}});
      }
    }
    return true;
  }

  bool hasStaticArray(clang::QualType type) const {
    type = type.getCanonicalType();
    if (const auto *array = llvm::dyn_cast_or_null<clang::ArrayType>(type.getTypePtrOrNull())) {
      if (array->getSizeModifier() == clang::ArraySizeModifier::Static) return true;
      return hasStaticArray(array->getElementType());
    }
    if (const auto *pointer = llvm::dyn_cast_or_null<clang::PointerType>(type.getTypePtrOrNull()))
      return hasStaticArray(pointer->getPointeeType());
    if (const auto *paren = llvm::dyn_cast_or_null<clang::ParenType>(type.getTypePtrOrNull()))
      return hasStaticArray(paren->getInnerType());
    return false;
  }

  bool VisitDecl(clang::Decl *decl) {
    // Anonymous aggregate members are represented by implicit FieldDecl and
    // RecordDecl nodes in Clang even though the JSON AST retains their source
    // nodes.  Keep those parser nodes when they have a main-file location.
    // Other implicit declarations are frontend scaffolding absent from the
    // envelope and remain excluded.
    if (decl->isImplicit() && !llvm::isa<clang::FieldDecl>(decl) &&
        !llvm::isa<clang::RecordDecl>(decl))
      return true;
    // Unnamed parameters are real parser nodes in Clang's JSON AST. Their
    // source declaration identity and QualType are needed by the envelope
    // even though the source supplies no spelling for a name. Keep the node
    // and join it by Clang's identity just like a named parameter.
    const auto occurrence = sourceOffset(decl, context->getSourceManager());
    if (!occurrence) return true;
    const auto sourceFile = [&]() -> std::optional<std::string> {
      const auto location = context->getSourceManager().getExpansionLoc(
          decl->getBeginLoc());
      if (context->getSourceManager().isInSystemHeader(location)) return std::nullopt;
      const auto filename = context->getSourceManager().getFilename(location);
      if (filename.empty()) return std::nullopt;
      return filename.str();
    }();
    if (const auto *record = llvm::dyn_cast<clang::RecordDecl>(decl)) {
      if (const auto *cppRecord = llvm::dyn_cast<clang::CXXRecordDecl>(record)) {
        // Clang's bases() accessor requires a complete definition. Forward
        // declarations are still parser nodes, but have no direct-base list.
        if (cppRecord->isCompleteDefinition()) {
          for (const auto &base : cppRecord->bases()) {
            llvm::json::Object row{{"kind", "StructuredBase"},
                                   {"record_id", nodeId(record)},
                                   {"type", base.getType().getAsString()},
                                   {"access", accessName(base.getAccessSpecifier())},
                                   {"written_access", accessName(base.getAccessSpecifierAsWritten())},
                                   {"virtual", base.isVirtual()}};
            const auto canonical = base.getType().getCanonicalType();
            if (const auto *baseType = canonical->getAs<clang::RecordType>())
              row["base_decl_id"] = nodeId(baseType->getDecl());
            rows.push_back(std::move(row));
          }
        }
      }
      if (record->isCompleteDefinition() && sourceFile &&
          !hasDependentLayout(clang::QualType(record->getTypeForDecl(), 0))) {
        const auto endLoc = clang::Lexer::getLocForEndOfToken(
            context->getSourceManager().getExpansionLoc(record->getEndLoc()), 0,
            context->getSourceManager(), clang::LangOptions());
        const auto finish = endLoc.isValid()
                                ? context->getSourceManager().getFileOffset(endLoc)
                                : *occurrence;
        const auto &layout = context->getASTRecordLayout(record);
        llvm::json::Array fields;
        unsigned index = 0;
        for (const clang::FieldDecl *field : record->fields()) {
          llvm::json::Object item{
              {"decl_id", nodeId(field)}, {"name", field->getNameAsString()},
              {"offset_bits", static_cast<int64_t>(layout.getFieldOffset(index))},
              {"bitfield", field->isBitField()},
              {"incomplete_array", field->getType()->isIncompleteArrayType()}};
          if (field->isBitField()) {
            if (const auto *width = field->getBitWidth()) {
              const llvm::APSInt value = width->EvaluateKnownConstInt(*context);
              item["width_bits"] = static_cast<int64_t>(value.getZExtValue());
            }
          }
          fields.push_back(std::move(item));
          ++index;
        }
        rows.push_back(llvm::json::Object{
            {"kind", "RecordLayout"}, {"decl_id", nodeId(record)},
            {"offset", *occurrence},
            {"token_length", static_cast<int64_t>(finish - *occurrence)},
            {"name", record->getNameAsString()},
            {"tag_kind", record->isUnion() ? "union" : "struct"},
            {"size_bytes", static_cast<int64_t>(layout.getSize().getQuantity())},
            {"alignment_bytes", static_cast<int64_t>(layout.getAlignment().getQuantity())},
            {"fields", std::move(fields)}});
      }
    }
    clang::QualType qualified;
    if (const auto *value = llvm::dyn_cast<clang::ValueDecl>(decl))
      qualified = value->getType();
    else if (const auto *alias = llvm::dyn_cast<clang::TypedefDecl>(decl))
      qualified = alias->getUnderlyingType();
    else
      return true;
    auto tree = typeTree(qualified, *context, 0);
    if (!tree) {
      llvm::json::Object row{
          {"kind", "StructuredType"}, {"decl_id", nodeId(decl)},
          {"offset", *occurrence},
          {"type", llvm::json::Object{{"kind", "unsupported"},
                                       {"reason", "unrepresented Clang QualType"}}}};
      if (sourceFile) row["source_file"] = *sourceFile;
      rows.push_back(std::move(row));
      return true;
    }
    llvm::json::Object row{{"kind", "StructuredType"},
                           {"decl_id", nodeId(decl)},
                           {"offset", *occurrence},
                           {"type", std::move(*tree)}};
    if (const auto *parameter = llvm::dyn_cast<clang::ParmVarDecl>(decl)) {
      if (hasStaticArray(parameter->getOriginalType()))
        row["unsupported_static_param"] = true;
    }
    if (const auto *constant = llvm::dyn_cast<clang::EnumConstantDecl>(decl)) {
      row["enum_value"] = static_cast<int64_t>(constant->getInitVal().getSExtValue());
    }
    if (const auto *parameter = llvm::dyn_cast<clang::ParmVarDecl>(decl)) {
      const auto *function = llvm::dyn_cast<clang::FunctionDecl>(
          parameter->getDeclContext());
      // C17 §6.9.1p10 orders evaluations in a function definition's
      // parameter list.  A prototype's array bounds describe its function
      // type and are not an evaluated parameter-bound sequence.
      if (!function || !function->isThisDeclarationADefinition()) {
        if (sourceFile) row["source_file"] = *sourceFile;
        rows.push_back(std::move(row));
        return true;
      }
      std::vector<const clang::VariableArrayType *> arrays;
      collectVariableArrays(parameter->getOriginalType(), arrays);
      std::vector<const clang::Expr *> bounds;
      for (const auto *array : arrays)
        if (array->getSizeExpr()) bounds.push_back(array->getSizeExpr());
      std::vector<const clang::Expr *> allBounds = parameterBounds;
      allBounds.insert(allBounds.end(), bounds.begin(), bounds.end());
      if (boundOrderConflict(allBounds)) row["unsupported_unsequenced_bound"] = true;
      parameterBounds.insert(parameterBounds.end(), bounds.begin(), bounds.end());
    }
    if (sourceFile) row["source_file"] = *sourceFile;
    rows.push_back(std::move(row));
    return true;
  }

  bool VisitExpr(clang::Expr *expr) {
    auto emit = [&](const clang::Expr *observed) {
      if (!observed) return;
      const auto offset = sourceOffset(observed, context->getSourceManager());
      auto endOffset = sourceEndOffset(observed, context->getSourceManager());
      // ImplicitValueInitExpr is a parser-owned node with no source range.
      // Its Clang identity and QualType remain valid, so retain it with a
      // zero provenance range. The identity join never consults this field.
      if ((!offset || !endOffset) &&
          llvm::isa<clang::ImplicitValueInitExpr>(observed)) {
        rows.push_back(llvm::json::Object{
            {"kind", "StructuredExprType"}, {"expr_id", nodeId(observed)},
            {"offset", 0}, {"end_offset", 0},
            {"expr_kind", observed->getStmtClassName()},
            {"type", typeTree(observed->getType(), *context, 0).value_or(
                         llvm::json::Object{{"kind", "unsupported"},
                                            {"reason", "QualType projection failed"}})}});
        return;
      }
      if (!offset || !endOffset) return;
      auto tree = typeTree(observed->getType(), *context, 0);
      if (!tree) {
        rows.push_back(llvm::json::Object{
            {"kind", "StructuredExprType"}, {"expr_id", nodeId(observed)},
            {"offset", *offset}, {"end_offset", *endOffset},
            {"expr_kind", observed->getStmtClassName()},
            {"type", llvm::json::Object{{"kind", "unsupported"},
                                         {"reason", "unrepresented Clang QualType"}}}});
        return;
      }
      llvm::json::Object row{{"kind", "StructuredExprType"},
                             {"expr_id", nodeId(observed)},
                             {"offset", *offset},
                             {"end_offset", *endOffset},
                             {"expr_kind", observed->getStmtClassName()},
                             {"type", std::move(*tree)}};
      if (const auto *init = llvm::dyn_cast<clang::InitListExpr>(observed)) {
        const auto *syntactic = init->getSyntacticForm();
        auto contains = [&](auto &&self, const clang::Stmt *root,
                            const clang::Stmt *target) -> bool {
          if (root == target) return true;
          const auto *rootExpr = llvm::dyn_cast<clang::Expr>(root);
          const auto *targetExpr = llvm::dyn_cast<clang::Expr>(target);
          if (rootExpr && targetExpr) {
            const auto rootOffset = sourceOffset(rootExpr, context->getSourceManager());
            const auto targetOffset = sourceOffset(targetExpr, context->getSourceManager());
            const auto rootEnd = sourceEndOffset(rootExpr, context->getSourceManager());
            const auto targetEnd = sourceEndOffset(targetExpr, context->getSourceManager());
            if (rootOffset && targetOffset && rootEnd && targetEnd &&
                *rootOffset == *targetOffset && *rootEnd == *targetEnd &&
                root->getStmtClass() == target->getStmtClass()) return true;
          }
          for (const clang::Stmt *child : root->children())
            if (child && self(self, child, target)) return true;
          return false;
        };
        bool overriddenWithEffects = false;
        if (syntactic && syntactic != init) {
          bool overrideShape = observed->getType()->isUnionType() &&
              syntactic->getNumInits() > 1;
          std::vector<std::string> fields;
          std::vector<unsigned> positionalFieldIndices;
          std::vector<unsigned> designatedFieldIndices;
          std::vector<unsigned> arrayIndices;
          std::vector<unsigned> positionalArrayIndices;
          unsigned nextArrayIndex = 0;
          const bool arrayInitializer = observed->getType()->isArrayType();
          const clang::RecordDecl *recordInitializer = nullptr;
          if (!arrayInitializer)
            if (const auto *recordType = observed->getType()->getAs<clang::RecordType>())
              recordInitializer = recordType->getDecl();
          unsigned nextFieldIndex = 0;
          for (unsigned index = 0; index < syntactic->getNumInits(); ++index) {
            const auto *initializer = syntactic->getInit(index);
            if (const auto *designated =
                    llvm::dyn_cast_or_null<clang::DesignatedInitExpr>(initializer)) {
              bool hasArrayDesignator = false;
              for (const auto &designator : designated->designators()) {
                if (designator.isFieldDesignator() && designator.getFieldName()) {
                  fields.push_back(designator.getFieldName()->getName().str());
                  if (recordInitializer) {
                    unsigned fieldIndex = 0;
                    for (const auto *field : recordInitializer->fields()) {
                      if (field->getIdentifier() == designator.getFieldName()) {
                        designatedFieldIndices.push_back(fieldIndex);
                        nextFieldIndex = fieldIndex + 1;
                        break;
                      }
                      ++fieldIndex;
                    }
                  }
                } else if (designator.isArrayDesignator())
                  {
                    arrayIndices.push_back(designator.getArrayIndex());
                    hasArrayDesignator = true;
                  }
                else if (designator.isArrayRangeDesignator())
                  overrideShape = true;
              }
              if (arrayInitializer) {
                if (!hasArrayDesignator)
                  positionalArrayIndices.push_back(nextArrayIndex++);
                for (const auto &designator : designated->designators())
                  if (designator.isArrayDesignator())
                    nextArrayIndex = designator.getArrayIndex() + 1;
              }
            } else if (arrayInitializer) {
              positionalArrayIndices.push_back(nextArrayIndex++);
            } else if (recordInitializer) {
              positionalFieldIndices.push_back(nextFieldIndex++);
            }
          }
          for (unsigned left = 0; left < fields.size(); ++left)
            for (unsigned right = left + 1; right < fields.size(); ++right)
              overrideShape = overrideShape || fields[left] == fields[right];
          for (unsigned left = 0; left < arrayIndices.size(); ++left)
            for (unsigned right = left + 1; right < arrayIndices.size(); ++right)
              overrideShape = overrideShape || arrayIndices[left] == arrayIndices[right];
          for (unsigned positional : positionalArrayIndices)
            for (unsigned designated : arrayIndices)
              overrideShape = overrideShape || positional == designated;
          for (unsigned left : positionalFieldIndices)
            for (unsigned right : designatedFieldIndices)
              overrideShape = overrideShape || left == right;
          // The semantic InitListExpr can omit an initializer whose target is
          // later overridden. Clang leaves the ordering and evaluation choice
          // unspecified in that shape. Compare the syntactic parser children
          // with the semantic children directly. Requiring the shape test
          // keeps distinct designators defined while positional/designated
          // collisions remain loud.
          auto potentiallyUndefined = [&](auto &&self, const clang::Stmt *node) -> bool {
            if (!node) return false;
            if (const auto *binary = llvm::dyn_cast<clang::BinaryOperator>(node)) {
              if (binary->getOpcode() == clang::BO_Div ||
                  binary->getOpcode() == clang::BO_Rem) {
                const auto *rhs = binary->getRHS()->IgnoreParenImpCasts();
                if (const auto *literal = llvm::dyn_cast<clang::IntegerLiteral>(rhs))
                  return literal->getValue() == 0;
                // A non-constant divisor can make evaluation of an omitted
                // initializer undefined.  Keep the parser-marked override
                // loud until that choice is modeled universally.
                return true;
              }
            }
            for (const clang::Stmt *child : node->children())
              if (child && self(self, child)) return true;
            return false;
          };
          if (overrideShape) for (unsigned index = 0;
                                  index < syntactic->getNumInits(); ++index) {
            const auto *initializer = syntactic->getInit(index);
            if (!initializer) continue;
            if (!initializer->HasSideEffects(*context) &&
                !potentiallyUndefined(potentiallyUndefined, initializer)) continue;
            const clang::Stmt *effect = initializer;
            if (const auto *designated =
                    llvm::dyn_cast<clang::DesignatedInitExpr>(initializer))
              effect = designated->getInit();
            bool retained = false;
            for (unsigned kept = 0; kept < init->getNumInits(); ++kept) {
              if (const auto *semantic = init->getInit(kept))
                retained = retained || contains(contains, semantic, effect);
            }
            overriddenWithEffects = overriddenWithEffects || !retained;
          }
        }
        row["overridden_initializers"] = overriddenWithEffects;
      }
      if (const auto *compound = llvm::dyn_cast<clang::CompoundAssignOperator>(observed)) {
        if (auto lhs = typeTree(compound->getComputationLHSType(), *context, 0))
          row["compute_lhs_type"] = std::move(*lhs);
        if (auto result = typeTree(compound->getComputationResultType(), *context, 0))
          row["compute_result_type"] = std::move(*result);
      }
      if (const auto *offset = llvm::dyn_cast<clang::OffsetOfExpr>(observed)) {
        clang::Expr::EvalResult evaluated;
        if (offset->EvaluateAsInt(evaluated, *context))
          row["offset_bytes"] =
              static_cast<int64_t>(evaluated.Val.getInt().getZExtValue());
      }
      rows.push_back(std::move(row));
    };
    emit(expr);
    if (auto *trait = llvm::dyn_cast<clang::UnaryExprOrTypeTraitExpr>(expr)) {
      clang::QualType operand = trait->getTypeOfArgument();
      llvm::json::Object row{
          {"kind", "StructuredExprArgType"},
          {"expr_id", nodeId(expr)},
          {"offset", sourceOffset(expr, context->getSourceManager()).value_or(0)},
          {"end_offset", sourceEndOffset(expr, context->getSourceManager()).value_or(0)},
          {"expr_kind", expr->getStmtClassName()},
          {"type", typeTree(operand, *context, 0).value_or(llvm::json::Object{
                       {"kind", "unsupported"},
                       {"reason", "unrepresented Clang operand QualType"}})}};
      if (trait->getKind() == clang::UETT_SizeOf) {
        // N3220 §6.5.4.4p2 and §6.7.7.3: sizes involving variable bounds
        // can require expression evaluation or leave it unspecified.
        FixedSizeOperand fixedSize;
        if (!operand->isIncompleteType() && !operand->isFunctionType() &&
            !operand->isSizelessType() && !operand->isVariablyModifiedType() &&
            !operand->isDependentType() && !operand->isInstantiationDependentType() &&
            !hasDependentLayout(operand) &&
            operand->isConstantSizeType() &&
            (trait->isArgumentType()
                 ? fixedSize.TraverseTypeLoc(trait->getArgumentTypeInfo()->getTypeLoc())
                 : fixedSize.TraverseStmt(trait->getArgumentExpr())))
          row["operand_size_bytes"] = context->getTypeSizeInChars(operand).getQuantity();
        std::vector<const clang::VariableArrayType *> arrays;
        collectVariableArrays(operand, arrays);
        if (!arrays.empty()) {
          row["bound_count"] = static_cast<int64_t>(arrays.size());
          llvm::json::Array bounds;
          bool unsupported = false;
          std::string unsupportedKind;
          for (const auto *array : arrays) {
            auto bound = boundExprJson(array->getSizeExpr(),
                                       context->getSourceManager());
            if (!bound) {
              unsupported = true;
              unsupportedKind = array->getSizeExpr()->getStmtClassName();
              break;
            }
            bounds.push_back(std::move(*bound));
          }
          if (unsupported) {
            row["unsupported_bound_kind"] = unsupportedKind;
          } else if (bounds.size() == 1) {
            row["bound_expr"] = std::move(bounds.front());
          } else {
            row["bound_exprs"] = std::move(bounds);
          }
        }
      }
      if (trait->getKind() == clang::UETT_AlignOf ||
          trait->getKind() == clang::UETT_PreferredAlignOf) {
        // Clang 21 ExprConstant.cpp, GetAlignOfType/GetAlignOfExpr:
        // the GNU operator uses preferred alignment; an expression naming
        // a declaration can carry a stronger alignment than its type.
        const clang::Expr *argument = trait->isArgumentType()
            ? nullptr : trait->getArgumentExpr()->IgnoreParens();
        if (const auto *ref = llvm::dyn_cast_or_null<clang::DeclRefExpr>(argument))
          row["operand_alignment_bytes"] =
              context->getDeclAlign(ref->getDecl(), true).getQuantity();
        else if (const auto *member = llvm::dyn_cast_or_null<clang::MemberExpr>(argument))
          row["operand_alignment_bytes"] =
              context->getDeclAlign(member->getMemberDecl(), true).getQuantity();
        else if (operand->isVoidType() && trait->getKind() == clang::UETT_PreferredAlignOf)
          row["operand_alignment_bytes"] = 1;
        else if (!operand->isIncompleteType() && !operand->isFunctionType() &&
                 !operand->isSizelessType() && !operand->isDependentType() &&
                 !operand->isInstantiationDependentType()) {
          if (operand.getQualifiers().hasUnaligned())
            row["operand_alignment_bytes"] = 1;
          else if (trait->getKind() == clang::UETT_PreferredAlignOf)
            row["operand_alignment_bytes"] =
                context->getPreferredTypeAlignInChars(operand).getQuantity();
          else
            row["operand_alignment_bytes"] =
                context->getTypeAlignInChars(operand).getQuantity();
        }
      }
      rows.push_back(std::move(row));
    }
    if (const auto *init = llvm::dyn_cast<clang::InitListExpr>(expr)) {
      // Clang's JSON dump may expose the syntactic or semantic InitListExpr
      // form depending on the parent. Observe both parser nodes so the
      // same-invocation identity join can retain whichever node the dump
      // carried, without falling back to a source-offset join.
      emit(init->getSyntacticForm());
      emit(init->getSemanticForm());
      // Array fillers and empty aggregate initializers are parser-owned
      // children that RecursiveASTVisitor does not visit through the normal
      // child range.  Emit those nodes explicitly so positional
      // zero-initialization remains node-for-node in the envelope.
      for (unsigned index = 0; index < init->getNumInits(); ++index)
        emit(init->getInit(index));
      emit(init->getArrayFiller());
    }
    return true;
  }
};

class Consumer : public clang::ASTConsumer {
public:
  void HandleTranslationUnit(clang::ASTContext &context) override {
    Visitor visitor;
    visitor.context = &context;
    visitor.TraverseDecl(context.getTranslationUnitDecl());
    llvm::errs() << "LEAN_C_STRUCTURED_TYPES="
                 << llvm::json::Value(std::move(visitor.rows)) << "\n";
    const auto &target = context.getTargetInfo();
    const auto addressSpace = clang::LangAS::Default;
    const bool zeroNullPointer = target.getCharWidth() == 8 &&
        target.getPointerWidth(addressSpace) == 64 &&
        target.getNullPointerValue(addressSpace) == 0;
    llvm::errs() << "LEAN_C_ZERO_NULL_POINTER="
                 << (zeroNullPointer ? "true" : "false") << "\n";
  }
};

class Action : public clang::PluginASTAction {
public:
  std::unique_ptr<clang::ASTConsumer> CreateASTConsumer(
      clang::CompilerInstance &, llvm::StringRef) override {
    return std::make_unique<Consumer>();
  }
  bool ParseArgs(const clang::CompilerInstance &compiler,
                 const std::vector<std::string> &args) override {
    if (!args.empty()) {
      auto id = compiler.getDiagnostics().getCustomDiagID(
          clang::DiagnosticsEngine::Error,
          "structured type probe accepts no plugin arguments");
      compiler.getDiagnostics().Report(id);
      return false;
    }
    return true;
  }
  ActionType getActionType() override { return AddAfterMainAction; }
};

clang::FrontendPluginRegistry::Add<Action> registration(
    "lean-c-structured-types", "emit parser-native C QualType trees");
} // namespace
