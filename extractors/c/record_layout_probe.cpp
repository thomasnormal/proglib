// Parser-native record-layout observations for the C extractor.
//
// ASTRecordLayout is Clang's own target/profile answer.  This probe reports
// it verbatim and emits a parser traversal ordinal for each complete
// RecordDecl. The extractor joins that ordinal to the AST node identity,
// never by a type spelling or a fabricated address. It is an observation
// instrument; it does not
// make aggregate semantics live in Lean.
#include "clang/AST/ASTConsumer.h"
#include "clang/AST/ParentMapContext.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/RecordLayout.h"
#include "clang/Basic/Version.h"
#include "clang/Frontend/CompilerInstance.h"
#include "clang/Frontend/FrontendPluginRegistry.h"
#include "clang/Lex/Lexer.h"
#include "llvm/Config/llvm-config.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/raw_ostream.h"
#include <memory>
#include <functional>
#include <string>
#include <vector>

#if CLANG_VERSION_MAJOR != 21 || CLANG_VERSION_MINOR != 1 || CLANG_VERSION_PATCHLEVEL != 8
#error "record layout probe supports only Clang 21.1.8"
#endif
#if LLVM_VERSION_MAJOR != 21 || LLVM_VERSION_MINOR != 1 || LLVM_VERSION_PATCH != 8
#error "record layout probe supports only LLVM 21.1.8"
#endif

namespace {

std::optional<llvm::json::Value>
boundExprJson(const clang::Expr *expression,
             const clang::SourceManager &sources) {
  if (!expression) return std::nullopt;
  const auto begin = sources.getExpansionLoc(expression->getBeginLoc());
  const auto end = clang::Lexer::getLocForEndOfToken(
      sources.getExpansionLoc(expression->getEndLoc()), 0, sources,
      clang::LangOptions());
  const auto line = sources.getSpellingLineNumber(begin);
  const auto endLine = sources.getSpellingLineNumber(end.isValid() ? end : begin);
  const auto col = sources.getSpellingColumnNumber(begin);
  const auto endCol = sources.getSpellingColumnNumber(end.isValid() ? end : begin);
  const auto offset = sources.isWrittenInMainFile(begin)
                          ? sources.getFileOffset(begin) : 0;
  const auto endOffset = end.isValid() && sources.isWrittenInMainFile(end)
                             ? sources.getFileOffset(end) : offset;
  auto span = [&]() {
    return llvm::json::Object{{"line", static_cast<int64_t>(line)},
                              {"offset", static_cast<int64_t>(offset)},
                              {"col", static_cast<int64_t>(col)},
                              {"end_line", static_cast<int64_t>(endLine)},
                              {"end_offset", static_cast<int64_t>(endOffset)},
                              {"end_col", static_cast<int64_t>(endCol)}};
  };
  const auto type = expression->getType().getAsString();
  if (const auto *literal = llvm::dyn_cast<clang::IntegerLiteral>(expression)) {
    llvm::SmallString<32> value;
    literal->getValue().toString(value, 10, false, false);
    return llvm::json::Object{{"kind", "IntegerLiteral"}, {"value", value.str().str()},
                              {"type", type}, {"span", span()}};
  }
  if (const auto *ref = llvm::dyn_cast<clang::DeclRefExpr>(expression)) {
    const auto loc = sources.getExpansionLoc(ref->getDecl()->getBeginLoc());
    const auto spelling = sources.getSpellingLoc(ref->getDecl()->getBeginLoc());
    const auto offset = sources.isWrittenInMainFile(loc)
                            ? sources.getFileOffset(loc) : 0;
    const auto spellingOffset = sources.isWrittenInMainFile(spelling)
                                    ? sources.getFileOffset(spelling) : 0;
    return llvm::json::Object{{"kind", "DeclRefExpr"},
                              {"decl_offset", static_cast<int64_t>(offset)},
                              {"decl_spelling_offset", static_cast<int64_t>(spellingOffset)},
                              {"name", ref->getDecl()->getNameAsString()},
                              {"decl_kind", ref->getDecl()->getDeclKindName()}, {"type", type},
                              {"span", span()}};
  }
  if (const auto *binary = llvm::dyn_cast<clang::BinaryOperator>(expression)) {
    auto lhs = boundExprJson(binary->getLHS(), sources);
    auto rhs = boundExprJson(binary->getRHS(), sources);
    if (!lhs || !rhs) return std::nullopt;
    return llvm::json::Object{{"kind", "BinaryOperator"}, {"op", binary->getOpcodeStr().str()},
                              {"lhs", std::move(*lhs)}, {"rhs", std::move(*rhs)}, {"type", type},
                              {"span", span()}};
  }
  if (const auto *conditional = llvm::dyn_cast<clang::ConditionalOperator>(expression)) {
    auto condition = boundExprJson(conditional->getCond(), sources);
    auto thenBranch = boundExprJson(conditional->getTrueExpr(), sources);
    auto elseBranch = boundExprJson(conditional->getFalseExpr(), sources);
    if (!condition || !thenBranch || !elseBranch) return std::nullopt;
    return llvm::json::Object{{"kind", "ConditionalOperator"},
                              {"cond", std::move(*condition)},
                              {"then", std::move(*thenBranch)},
                              {"else", std::move(*elseBranch)},
                              {"type", type}, {"span", span()}};
  }
  if (const auto *unary = llvm::dyn_cast<clang::UnaryOperator>(expression)) {
    auto sub = boundExprJson(unary->getSubExpr(), sources);
    if (!sub) return std::nullopt;
    return llvm::json::Object{{"kind", "UnaryOperator"}, {"op", clang::UnaryOperator::getOpcodeStr(unary->getOpcode()).str()},
                              {"sub", std::move(*sub)}, {"postfix", unary->isPostfix()}, {"type", type},
                              {"span", span()}};
  }
  if (const auto *paren = llvm::dyn_cast<clang::ParenExpr>(expression)) {
    auto sub = boundExprJson(paren->getSubExpr(), sources);
    if (!sub) return std::nullopt;
    return llvm::json::Object{{"kind", "ParenExpr"}, {"sub", std::move(*sub)}, {"type", type}, {"span", span()}};
  }
  if (const auto *cast = llvm::dyn_cast<clang::ImplicitCastExpr>(expression)) {
    auto sub = boundExprJson(cast->getSubExpr(), sources);
    if (!sub) return std::nullopt;
    return llvm::json::Object{{"kind", "ImplicitCastExpr"},
                              {"cast", cast->getCastKindName()}, {"sub", std::move(*sub)}, {"type", type},
                              {"span", span()}};
  }
  if (const auto *call = llvm::dyn_cast<clang::CallExpr>(expression)) {
    return llvm::json::Object{{"kind", "CallExpr"}, {"type", type},
                              {"callee", call->getDirectCallee()
                                  ? call->getDirectCallee()->getNameAsString() : ""},
                              {"unsupported", true}};
  }
  return std::nullopt;
}

const clang::Expr *firstWriteExpr(const clang::Expr *expression) {
  if (!expression) return nullptr;
  expression = expression->IgnoreParenImpCasts();
  if (const auto *unary = llvm::dyn_cast<clang::UnaryOperator>(expression))
    if (unary->isIncrementDecrementOp()) return unary;
  for (const clang::Stmt *child : expression->children())
    if (const auto *expr = llvm::dyn_cast_or_null<clang::Expr>(child))
      if (const auto *found = firstWriteExpr(expr)) return found;
  return nullptr;
}

class Visitor : public clang::RecursiveASTVisitor<Visitor> {
public:
  llvm::json::Array records;
  clang::ASTContext *context = nullptr;
  unsigned recordIndex = 0;

  // Clang's default visitor skips the bodies of implicit template
  // instantiations.  Layout observations for a dependent local therefore
  // never reach VisitVarDecl unless concrete instantiations are traversed.
  // The template pattern still passes through the dependent-type guards
  // below, while each instantiated body contributes its concrete QualType.
  bool shouldVisitTemplateInstantiations() const { return true; }

  bool boundHasWrite(const clang::Expr *expression) const {
    if (!expression) return false;
    expression = expression->IgnoreParenImpCasts();
    if (const auto *unary = llvm::dyn_cast<clang::UnaryOperator>(expression)) {
      if (unary->isIncrementDecrementOp()) return true;
    }
    if (llvm::isa<clang::CallExpr>(expression)) return true;
    if (const auto *binary = llvm::dyn_cast<clang::BinaryOperator>(expression)) {
      if (binary->isAssignmentOp()) return true;
    }
    for (const clang::Stmt *child : expression->children())
      if (child && boundHasWrite(llvm::dyn_cast<clang::Expr>(child))) return true;
    return false;
  }

  bool boundHasDivisionByZero(const clang::Expr *expression) const {
    if (!expression) return false;
    expression = expression->IgnoreParenImpCasts();
    if (const auto *binary = llvm::dyn_cast<clang::BinaryOperator>(expression)) {
      if (binary->getOpcode() == clang::BO_Div || binary->getOpcode() == clang::BO_Rem) {
        clang::Expr::EvalResult result;
        if (binary->getRHS()->EvaluateAsRValue(result, *context) &&
            result.Val.isInt() && result.Val.getInt() == 0) return true;
        const auto *rhs = binary->getRHS()->IgnoreParenImpCasts();
        if (const auto *ref = llvm::dyn_cast<clang::DeclRefExpr>(rhs))
          if (const auto *var = llvm::dyn_cast<clang::VarDecl>(ref->getDecl())) {
            clang::Expr::EvalResult rhsResult;
            if (var->getInit() && var->getInit()->EvaluateAsRValue(rhsResult, *context) &&
                rhsResult.Val.isInt() && rhsResult.Val.getInt() == 0) return true;
          }
      }
    }
    for (const clang::Stmt *child : expression->children())
      if (child && boundHasDivisionByZero(llvm::dyn_cast<clang::Expr>(child))) return true;
    return false;
  }

  bool boundReadsIndeterminate(const clang::Expr *expression) const {
    if (!expression) return false;
    expression = expression->IgnoreParenImpCasts();
    if (const auto *ref = llvm::dyn_cast<clang::DeclRefExpr>(expression)) {
      if (const auto *var = llvm::dyn_cast<clang::VarDecl>(ref->getDecl()))
        if (var->isLocalVarDecl() && !var->hasInit()) return true;
    }
    for (const clang::Stmt *child : expression->children())
      if (child && boundReadsIndeterminate(llvm::dyn_cast<clang::Expr>(child))) return true;
    return false;
  }

  bool boundIsNonPositive(const clang::Expr *expression) const {
    if (!expression) return false;
    expression = expression->IgnoreParenImpCasts();
    clang::Expr::EvalResult result;
    if (expression->EvaluateAsRValue(result, *context) && result.Val.isInt() &&
        result.Val.getInt() <= 0)
      return true;
    if (const auto *ref = llvm::dyn_cast<clang::DeclRefExpr>(expression)) {
      if (const auto *var = llvm::dyn_cast<clang::VarDecl>(ref->getDecl())) {
        clang::Expr::EvalResult initResult;
        if (var->getInit() && var->getInit()->EvaluateAsRValue(initResult, *context) &&
            initResult.Val.isInt() && initResult.Val.getInt() <= 0)
          return true;
      }
    }
    return false;
  }

  bool nestedBoundHasWrite(clang::QualType type, bool nested = false) const {
    if (const auto *variable = llvm::dyn_cast_or_null<clang::VariableArrayType>(type.getTypePtrOrNull())) {
      if (nested && boundHasWrite(variable->getSizeExpr())) return true;
      return nestedBoundHasWrite(variable->getElementType(), true);
    }
    if (const auto *dependent = llvm::dyn_cast_or_null<clang::DependentSizedArrayType>(type.getTypePtrOrNull())) {
      if (nested && boundHasWrite(dependent->getSizeExpr())) return true;
      return nestedBoundHasWrite(dependent->getElementType(), nested);
    }
    if (const auto *array = llvm::dyn_cast_or_null<clang::ArrayType>(type.getTypePtrOrNull())) {
      return nestedBoundHasWrite(array->getElementType(), nested);
    }
    if (const auto *pointer = llvm::dyn_cast_or_null<clang::PointerType>(type.getTypePtrOrNull()))
      return nestedBoundHasWrite(pointer->getPointeeType(), nested);
    if (const auto *paren = llvm::dyn_cast_or_null<clang::ParenType>(type.getTypePtrOrNull()))
      return nestedBoundHasWrite(paren->getInnerType(), nested);
    return false;
  }

  bool boundHasArithmeticOperator(const clang::Expr *expression) const {
    if (!expression) return false;
    expression = expression->IgnoreParenImpCasts();
    if (const auto *binary = llvm::dyn_cast<clang::BinaryOperator>(expression)) {
      if (binary->getOpcode() == clang::BO_Div || binary->getOpcode() == clang::BO_Rem ||
          binary->isCompoundAssignmentOp()) return true;
    }
    for (const clang::Stmt *child : expression->children())
      if (child && boundHasArithmeticOperator(llvm::dyn_cast<clang::Expr>(child))) return true;
    return false;
  }

  unsigned boundDeclRefCount(const clang::Expr *expression) const {
    if (!expression) return 0;
    unsigned count = llvm::isa<clang::DeclRefExpr>(expression->IgnoreParenImpCasts()) ? 1 : 0;
    for (const clang::Stmt *child : expression->children())
      if (child) count += boundDeclRefCount(llvm::dyn_cast<clang::Expr>(child));
    return count;
  }

  bool boundAssignmentReadsOther(const clang::Expr *expression) const {
    expression = expression ? expression->IgnoreParenImpCasts() : nullptr;
    const auto *binary = llvm::dyn_cast_or_null<clang::BinaryOperator>(expression);
    if (!binary || !binary->isAssignmentOp()) return false;
    const auto *lhs = llvm::dyn_cast<clang::DeclRefExpr>(binary->getLHS()->IgnoreParenImpCasts());
    const auto *rhs = binary->getRHS();
    if (!lhs) return true;
    struct Walker : clang::RecursiveASTVisitor<Walker> {
      const clang::ValueDecl *lhs;
      bool other = false;
      bool VisitDeclRefExpr(clang::DeclRefExpr *ref) {
        if (ref->getDecl() != lhs) other = true;
        return true;
      }
    } walker;
    walker.lhs = lhs->getDecl();
    walker.TraverseStmt(const_cast<clang::Expr *>(rhs));
    return walker.other;
  }

  bool castNeedsContainment(const clang::CStyleCastExpr *expr) const {
    std::function<unsigned(clang::QualType)> variableArrayCount =
        [&](clang::QualType type) -> unsigned {
      if (llvm::isa_and_nonnull<clang::VariableArrayType>(type.getTypePtrOrNull()))
        return 1 + variableArrayCount(
            llvm::cast<clang::VariableArrayType>(type.getTypePtr())->getElementType());
      if (const auto *dependent = llvm::dyn_cast_or_null<clang::DependentSizedArrayType>(type.getTypePtrOrNull()))
        return 1 + variableArrayCount(dependent->getElementType());
      if (const auto *array = llvm::dyn_cast_or_null<clang::ArrayType>(type.getTypePtrOrNull()))
        return variableArrayCount(array->getElementType());
      if (const auto *pointer = llvm::dyn_cast_or_null<clang::PointerType>(type.getTypePtrOrNull()))
        return variableArrayCount(pointer->getPointeeType());
      if (const auto *paren = llvm::dyn_cast_or_null<clang::ParenType>(type.getTypePtrOrNull()))
        return variableArrayCount(paren->getInnerType());
      return 0;
    };
    const auto spelling = expr->getType().getAsString();
    // Multiple VLA dimensions with side-effect-free bounds are ordinary
    // parser-native VM types.  The evaluator can reuse each declaration's
    // cached extent.  Containment remains a refusal only when a nested bound
    // has a write, where C23 leaves the evaluation order unspecified.
    return nestedBoundHasWrite(expr->getType());
  }

  unsigned directCallCount(const clang::FunctionDecl *target) const {
    struct Counter : clang::RecursiveASTVisitor<Counter> {
      const clang::FunctionDecl *target;
      unsigned count = 0;
      bool VisitCallExpr(clang::CallExpr *call) {
        if (const auto *callee = call->getDirectCallee())
          if (callee->getCanonicalDecl() == target->getCanonicalDecl()) ++count;
        return true;
      }
    } counter;
    counter.target = target;
    counter.TraverseDecl(context->getTranslationUnitDecl());
    return counter.count;
  }

  bool hasTypeofVla(clang::QualType type) const {
    if (const auto *typeofType = llvm::dyn_cast_or_null<clang::TypeOfType>(type.getTypePtrOrNull()))
      return findVariableArray(typeofType->getUnmodifiedType()) != nullptr;
    if (const auto *typeofExpr = llvm::dyn_cast_or_null<clang::TypeOfExprType>(type.getTypePtrOrNull()))
      return findVariableArray(typeofExpr->getUnderlyingExpr()->getType()) != nullptr;
    if (const auto *array = llvm::dyn_cast_or_null<clang::ArrayType>(type.getTypePtrOrNull()))
      return hasTypeofVla(array->getElementType());
    if (const auto *pointer = llvm::dyn_cast_or_null<clang::PointerType>(type.getTypePtrOrNull()))
      return hasTypeofVla(pointer->getPointeeType());
    if (const auto *paren = llvm::dyn_cast_or_null<clang::ParenType>(type.getTypePtrOrNull()))
      return hasTypeofVla(paren->getInnerType());
    return false;
  }

  // A direct typeof(type-name) containing a VLA has the C23 containment wall
  // used by the extractor.  typeof(expression) is a separate construct and
  // remains available to the evaluator when its operand is modeled.
  bool hasTypeofTypeVla(clang::QualType type) const {
    if (llvm::isa_and_nonnull<clang::TypeOfType>(type.getTypePtrOrNull()))
      return findVariableArray(type) != nullptr;
    if (const auto *array = llvm::dyn_cast_or_null<clang::ArrayType>(type.getTypePtrOrNull()))
      return hasTypeofTypeVla(array->getElementType());
    if (const auto *pointer = llvm::dyn_cast_or_null<clang::PointerType>(type.getTypePtrOrNull()))
      return hasTypeofTypeVla(pointer->getPointeeType());
    if (const auto *paren = llvm::dyn_cast_or_null<clang::ParenType>(type.getTypePtrOrNull()))
      return hasTypeofTypeVla(paren->getInnerType());
    return false;
  }

  // Parameter array declarators are adjusted to pointers in the ordinary
  // type, but their original QualType still contains the VLA node. Walk the
  // parser's type graph so a bound nested below a pointer or another array is
  // retained with the parameter observation.
  const clang::VariableArrayType *findVariableArray(clang::QualType type) const {
    if (const auto *variable =
            llvm::dyn_cast_or_null<clang::VariableArrayType>(
                type.getTypePtrOrNull()))
      return variable;
    if (const auto *array = llvm::dyn_cast_or_null<clang::ArrayType>(
            type.getTypePtrOrNull()))
      return findVariableArray(array->getElementType());
    if (const auto *pointer = llvm::dyn_cast_or_null<clang::PointerType>(
            type.getTypePtrOrNull()))
      return findVariableArray(pointer->getPointeeType());
    if (const auto *paren = llvm::dyn_cast_or_null<clang::ParenType>(
            type.getTypePtrOrNull()))
      return findVariableArray(paren->getInnerType());
    if (const auto *typeofType = llvm::dyn_cast_or_null<clang::TypeOfType>(
            type.getTypePtrOrNull()))
      return findVariableArray(typeofType->getUnmodifiedType());
    if (const auto *typeofExpr = llvm::dyn_cast_or_null<clang::TypeOfExprType>(
            type.getTypePtrOrNull()))
      return findVariableArray(typeofExpr->getUnderlyingExpr()->getType());
    return nullptr;
  }

  void collectVariableArrays(
      clang::QualType type,
      std::vector<const clang::VariableArrayType *> &result) const {
    if (type.isNull()) return;
    type = type.getCanonicalType();
    if (const auto *variable = llvm::dyn_cast_or_null<clang::VariableArrayType>(
            type.getTypePtrOrNull())) {
      result.push_back(variable);
      collectVariableArrays(variable->getElementType(), result);
      return;
    }
    if (const auto *array = llvm::dyn_cast_or_null<clang::ArrayType>(
            type.getTypePtrOrNull())) {
      collectVariableArrays(array->getElementType(), result);
      return;
    }
    if (const auto *pointer = llvm::dyn_cast_or_null<clang::PointerType>(
            type.getTypePtrOrNull())) {
      collectVariableArrays(pointer->getPointeeType(), result);
      return;
    }
    if (const auto *paren = llvm::dyn_cast_or_null<clang::ParenType>(
            type.getTypePtrOrNull()))
      collectVariableArrays(paren->getInnerType(), result);
  }

  const clang::TypeOfExprType *findTypeofExpr(clang::QualType type) const {
    if (type.isNull()) return nullptr;
    if (const auto *typeofExpr = llvm::dyn_cast_or_null<clang::TypeOfExprType>(
            type.getTypePtrOrNull()))
      return typeofExpr;
    if (const auto *pointer = llvm::dyn_cast_or_null<clang::PointerType>(
            type.getTypePtrOrNull()))
      return findTypeofExpr(pointer->getPointeeType());
    if (const auto *array = llvm::dyn_cast_or_null<clang::ArrayType>(
            type.getTypePtrOrNull()))
      return findTypeofExpr(array->getElementType());
    if (const auto *paren = llvm::dyn_cast_or_null<clang::ParenType>(
            type.getTypePtrOrNull()))
      return findTypeofExpr(paren->getInnerType());
    return nullptr;
  }

  void emitTypeLayout(clang::QualType type, clang::SourceLocation beginLoc,
                      clang::SourceLocation endLoc,
                      const clang::VarDecl *owner = nullptr) {
    const auto &sources = context->getSourceManager();
    const auto loc = sources.getExpansionLoc(beginLoc);
    if (!sources.isWrittenInMainFile(loc) || type->isIncompleteType()) return;
    // A dependent type has no layout until Clang instantiates its enclosing
    // template. The visitor sees that concrete QualType in the instantiated
    // body and emits its layout there. Asking ASTContext for a layout at the
    // pattern point would abort an otherwise valid translation unit.
    if (type->isDependentType()) return;
    const auto end = clang::Lexer::getLocForEndOfToken(
        sources.getExpansionLoc(endLoc), 0, sources, clang::LangOptions());
    const auto beginOffset = sources.getFileOffset(loc);
    const auto finish = end.isValid() ? sources.getFileOffset(end) : beginOffset;
    const auto size = context->getTypeSizeInChars(type);
    const auto align = context->getTypeAlignInChars(type);
    llvm::json::Object item{
        {"kind", "TypeLayout"},
        {"offset", static_cast<int64_t>(beginOffset)},
        {"token_length", static_cast<int64_t>(finish - beginOffset)},
        {"type", type.getAsString()},
        {"size_bytes", static_cast<int64_t>(size.getQuantity())},
        {"alignment_bytes", static_cast<int64_t>(align.getQuantity())}};
    const clang::TypeOfExprType *typeofExpr = findTypeofExpr(type);
    if (!typeofExpr && owner)
      typeofExpr = findTypeofExpr(owner->getType());
    if (typeofExpr) {
      if (auto payload = boundExprJson(typeofExpr->getUnderlyingExpr(), sources))
        item["typeof_expr"] = std::move(*payload);
      if (const auto *effect = firstWriteExpr(typeofExpr->getUnderlyingExpr()))
        if (auto payload = boundExprJson(effect, sources))
          item["type_expr"] = std::move(*payload);
    }
    if (type->isPointerType()) {
      const auto pointee = type->getPointeeType();
      if (!pointee->isIncompleteType()) {
        const auto pointeeSize = context->getTypeSizeInChars(pointee);
        item["pointee_size_bytes"] =
            static_cast<int64_t>(pointeeSize.getQuantity());
      }
    }
    if (type->isArrayType()) {
      const auto element = type->getArrayElementTypeNoTypeQual();
      if (!element->isIncompleteType()) {
        const auto elementSize = context->getTypeSizeInChars(element);
        item["element_type"] = clang::QualType(element, 0).getAsString();
        item["element_size_bytes"] =
            static_cast<int64_t>(elementSize.getQuantity());
      }
      if (const auto *variable = findVariableArray(type)) {
        const auto *boundExpr = variable->getSizeExpr()->IgnoreParenImpCasts();
        if (auto boundPayload = boundExprJson(boundExpr, sources))
          item["bound_expr"] = std::move(*boundPayload);
        if (const auto *bound = llvm::dyn_cast<clang::DeclRefExpr>(boundExpr)) {
          const auto boundLoc = sources.getExpansionLoc(bound->getDecl()->getBeginLoc());
          if (sources.isWrittenInMainFile(boundLoc))
            item["bound_decl_offset"] =
                static_cast<int64_t>(sources.getFileOffset(boundLoc));
        }
      std::vector<const clang::VariableArrayType *> bounds;
      collectVariableArrays(type, bounds);
      llvm::json::Array boundPayloads;
      for (const auto *nested : bounds)
        if (auto payload = boundExprJson(
                nested->getSizeExpr()->IgnoreParenImpCasts(), sources))
          boundPayloads.push_back(std::move(*payload));
      if (!boundPayloads.empty()) item["bound_exprs"] = std::move(boundPayloads);
      }
    }
    records.push_back(std::move(item));
  }

  bool VisitRecordDecl(clang::RecordDecl *record) {
    const unsigned recordOrdinal = recordIndex++;
    if (!record->isCompleteDefinition() || record->isDependentType()) return true;
    const auto &sources = context->getSourceManager();
    const auto loc = sources.getExpansionLoc(record->getBeginLoc());
    // User-header records are part of the same parser translation unit and
    // must retain their layout identity. System-header declarations remain
    // outside the envelope because their implementation ABI is external.
    if (sources.isInSystemHeader(loc)) return true;
    const auto end_loc = clang::Lexer::getLocForEndOfToken(
        sources.getExpansionLoc(record->getEndLoc()), 0, sources,
        clang::LangOptions());
    const auto begin = sources.getFileOffset(loc);
    const auto finish = end_loc.isValid() ? sources.getFileOffset(end_loc) : begin;
    const auto &layout = context->getASTRecordLayout(record);
    llvm::json::Array fields;
    unsigned index = 0;
    for (const clang::FieldDecl *field : record->fields()) {
      llvm::json::Object item{
          {"name", field->getNameAsString()},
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
    llvm::json::Object item{
        {"kind", "RecordLayout"},
        {"record_index", static_cast<int64_t>(recordOrdinal)},
        {"offset", static_cast<int64_t>(begin)},
        {"token_length", static_cast<int64_t>(finish - begin)},
        {"name", record->getNameAsString()},
        {"tag_kind", record->isUnion() ? "union" : "struct"},
        {"size_bytes", static_cast<int64_t>(layout.getSize().getQuantity())},
        {"alignment_bytes", static_cast<int64_t>(layout.getAlignment().getQuantity())},
        {"fields", std::move(fields)}};
    records.push_back(std::move(item));
    return true;
  }

  bool VisitVarDecl(clang::VarDecl *decl) {
    if (decl->isImplicit() || llvm::isa<clang::ParmVarDecl>(decl)) return true;
    if (decl->getType().getAsString().find("typeof (") != std::string::npos)
      llvm::errs() << "TYPEOF_CLASS " << decl->getType()->getTypeClassName() << "\n";
    if (decl->getStorageClass() == clang::SC_Static && findVariableArray(decl->getType())) {
      llvm::json::Object item{{"kind", "TypeLayout"}, {"offset", static_cast<int64_t>(0)},
                              {"token_length", static_cast<int64_t>(1)},
                              {"type", decl->getType().getAsString()}, {"size_bytes", 0},
                              {"alignment_bytes", 1}, {"unsupported_static_vla", true}};
      records.push_back(std::move(item));
      return true;
    }
    if (findVariableArray(decl->getType()) &&
        boundHasWrite(findVariableArray(decl->getType())->getSizeExpr())) {
      emitVlaDecl(decl->getType(), decl->getBeginLoc(), decl->getEndLoc(),
                  false, false, false, decl);
      return true;
    }
    if (nestedBoundHasWrite(decl->getType())) {
      emitVlaDecl(decl->getType(), decl->getBeginLoc(), decl->getEndLoc(),
                  false, false, false, decl);
      return true;
    }
    if (decl->getType()->isPointerType() && findVariableArray(decl->getType())) {
      emitVlaDecl(decl->getType(), decl->getBeginLoc(), decl->getEndLoc(),
                  false, false, false, decl);
      return true;
    }
    emitTypeLayout(decl->getType(), decl->getBeginLoc(), decl->getEndLoc(), decl);
    return true;
  }

  bool VisitParmVarDecl(clang::ParmVarDecl *decl) {
    if (decl->isImplicit()) return true;
    const auto &sources = context->getSourceManager();
    const auto loc = sources.getExpansionLoc(decl->getBeginLoc());
    if (!sources.isWrittenInMainFile(loc)) return true;
    const auto end = clang::Lexer::getLocForEndOfToken(
        sources.getExpansionLoc(decl->getEndLoc()), 0, sources,
        clang::LangOptions());
    const auto begin = sources.getFileOffset(loc);
    const auto finish = end.isValid() ? sources.getFileOffset(end) : begin;
    if (const auto *original = llvm::dyn_cast_or_null<clang::ArrayType>(
            decl->getOriginalType().getTypePtrOrNull())) {
      if (original->getSizeModifier() == clang::ArraySizeModifier::Static) {
        if (const auto *constant = llvm::dyn_cast<clang::ConstantArrayType>(original)) {
          if (constant->getSize().uge(3)) {
            llvm::json::Object item{{"kind", "TypeLayout"},
                                    {"offset", static_cast<int64_t>(begin)},
                                    {"token_length", static_cast<int64_t>(finish - begin)},
                                    {"type", decl->getOriginalType().getAsString()}, {"size_bytes", 0},
                                    {"alignment_bytes", 1}, {"unsupported_static_parameter_minimum", true}};
            records.push_back(std::move(item));
            return true;
          }
        } else {
          llvm::json::Object item{{"kind", "TypeLayout"},
                                  {"offset", static_cast<int64_t>(begin)},
                                  {"token_length", static_cast<int64_t>(finish - begin)},
                                  {"type", decl->getOriginalType().getAsString()}, {"size_bytes", 0},
                                  {"alignment_bytes", 1}, {"unsupported_static_parameter_minimum", true}};
          records.push_back(std::move(item));
          return true;
        }
      }
    }
    const auto *array = findVariableArray(decl->getOriginalType());
    if (!array) return true;
    llvm::json::Object item{
        {"kind", "TypeLayout"}, {"offset", static_cast<int64_t>(begin)},
        {"token_length", static_cast<int64_t>(finish - begin)},
        {"type", decl->getOriginalType().getAsString()}, {"size_bytes", 0},
        {"alignment_bytes", 1}};
    if (array->getSizeModifier() == clang::ArraySizeModifier::Static) {
      if (const auto *constant = llvm::dyn_cast<clang::ConstantArrayType>(array)) {
        if (constant->getSize().uge(3)) item["unsupported_static_parameter_minimum"] = true;
      } else {
        item["unsupported_static_parameter_minimum"] = true;
      }
    }
    if (!array->getSizeExpr()) {
      item["unsupported_vla"] = true;
      records.push_back(std::move(item));
      return true;
    }
    if (auto payload = boundExprJson(
            array->getSizeExpr()->IgnoreParenImpCasts(), sources))
      item["bound_expr"] = std::move(*payload);
    if (boundHasDivisionByZero(array->getSizeExpr()))
      item["unsupported_bound_division_by_zero"] = true;
    if (boundReadsIndeterminate(array->getSizeExpr()))
      item["unsupported_indeterminate_bound"] = true;
    records.push_back(std::move(item));
    return true;
  }

  void emitVlaDecl(clang::QualType type, clang::SourceLocation beginLoc,
                   clang::SourceLocation endLoc, bool pureCast = false,
                   bool typedefDecl = false, bool castContainment = false,
                   const clang::VarDecl *owner = nullptr) {
    const auto *array = findVariableArray(type);
    if (!array) return;
    const auto &sources = context->getSourceManager();
    const auto loc = sources.getExpansionLoc(beginLoc);
    if (!sources.isWrittenInMainFile(loc)) return;
    const auto end = clang::Lexer::getLocForEndOfToken(
        sources.getExpansionLoc(endLoc), 0, sources, clang::LangOptions());
    const auto begin = sources.getFileOffset(loc);
    const auto finish = end.isValid() ? sources.getFileOffset(end) : begin;
    const auto objectSize = context->getTypeSizeInChars(type);
    const auto objectAlign = context->getTypeAlignInChars(type);
    llvm::json::Object item{
        {"kind", "TypeLayout"}, {"offset", static_cast<int64_t>(begin)},
        {"token_length", static_cast<int64_t>(finish - begin)},
        {"type", type.getAsString()},
        {"size_bytes", static_cast<int64_t>(objectSize.getQuantity())},
        {"alignment_bytes", static_cast<int64_t>(objectAlign.getQuantity())},
        {"block_vla", true}};
    if (owner) {
      const auto *typeofExpr = findTypeofExpr(owner->getType());
      if (!typeofExpr && owner->getTypeSourceInfo())
        typeofExpr = findTypeofExpr(owner->getTypeSourceInfo()->getType());
      if (typeofExpr) {
        if (auto payload = boundExprJson(typeofExpr->getUnderlyingExpr(), sources))
          item["typeof_expr"] = std::move(*payload);
      }
    }
    // A direct typeof(type-name) whose underlying parser type is a
    // pointer-to-VLA remains an explicit containment wall.  The array form
    // is admitted because its declaration-time bound can be cached.  Query
    // Clang's TypeOfType and PointerType nodes directly rather than inspecting
    // the displayed type spelling.
    bool directTypeofPointerVla = false;
    if (owner) {
      if (const auto *typeofType =
              owner->getType()->getAs<clang::TypeOfType>()) {
        const clang::QualType underlying = typeofType->getUnmodifiedType();
        directTypeofPointerVla = underlying->isPointerType() &&
                                 findVariableArray(underlying) != nullptr;
      }
    }
    if (directTypeofPointerVla) item["unsupported_typeof_vla"] = true;
    const auto element = array->getElementType();
    if (!element->isIncompleteType()) {
      const auto elementSize = context->getTypeSizeInChars(element);
      item["element_type"] = element.getAsString();
      item["element_size_bytes"] =
          static_cast<int64_t>(elementSize.getQuantity());
      if (elementSize.getQuantity() == 0) {
        if (const auto *typeofElement = llvm::dyn_cast_or_null<clang::TypeOfExprType>(
                element.getTypePtrOrNull())) {
          const auto underlying = typeofElement->getUnderlyingExpr()->getType();
          if (const auto *underlyingArray = underlying->getAsArrayTypeUnsafe()) {
            const auto inner = underlyingArray->getElementType();
            if (!inner->isIncompleteType())
              item["element_size_bytes"] = static_cast<int64_t>(
                  context->getTypeSizeInChars(inner).getQuantity());
          }
        }
        const auto canonicalElement = element.getCanonicalType();
        if (const auto *typeofElement = llvm::dyn_cast_or_null<clang::TypeOfType>(
                canonicalElement.getTypePtrOrNull())) {
          const auto underlying = typeofElement->getUnmodifiedType();
          if (const auto *underlyingArray = underlying->getAsArrayTypeUnsafe()) {
            const auto inner = underlyingArray->getElementType();
            if (!inner->isIncompleteType())
              item["element_size_bytes"] = static_cast<int64_t>(
                  context->getTypeSizeInChars(inner).getQuantity());
          }
        }
      }
    } else {
      if (const auto *typeofElement = llvm::dyn_cast_or_null<clang::TypeOfExprType>(
              element.getTypePtrOrNull())) {
        const auto underlying = typeofElement->getUnderlyingExpr()->getType();
        if (const auto *underlyingArray = underlying->getAsArrayTypeUnsafe())
          item["element_size_bytes"] = static_cast<int64_t>(context->getTypeSizeInChars(
              underlyingArray->getElementType()).getQuantity());
      }
    }
    const auto *bound = array->getSizeExpr()->IgnoreParenImpCasts();
    if (castContainment) item["unsupported_vla_cast"] = true;
    if (boundHasWrite(bound) &&
        (boundHasArithmeticOperator(bound) || boundAssignmentReadsOther(bound)))
      item["unsupported_pointer_vla_side_effect"] = true;
    if (typedefDecl && boundHasWrite(bound) && type->isPointerType())
      item["unsupported_pointer_vla_side_effect"] = true;
    if (const auto *ref = llvm::dyn_cast<clang::DeclRefExpr>(bound)) {
      if (const auto *var = llvm::dyn_cast<clang::VarDecl>(ref->getDecl())) {
        clang::Expr::EvalResult result;
        if (var->getInit() && var->getInit()->EvaluateAsRValue(result, *context) &&
            result.Val.isInt() && result.Val.getInt() <= 0) {
          item["unsupported_nonpositive_bound"] = true;
          if (pureCast) item["unsupported_nonpositive_cast"] = true;
        }
      }
    }
    std::vector<const clang::VariableArrayType *> bounds;
    collectVariableArrays(type, bounds);
    if (pureCast)
      for (const auto *nested : bounds)
        if (boundIsNonPositive(nested->getSizeExpr())) {
          item["unsupported_nonpositive_cast"] = true;
          break;
        }
    llvm::json::Array boundPayloads;
    for (const auto *nested : bounds)
      if (auto payload = boundExprJson(
              nested->getSizeExpr()->IgnoreParenImpCasts(), sources))
        boundPayloads.push_back(std::move(*payload));
    if (!boundPayloads.empty()) item["bound_exprs"] = std::move(boundPayloads);
    if (const auto *ref = llvm::dyn_cast<clang::DeclRefExpr>(bound)) {
      const auto boundLoc = sources.getExpansionLoc(ref->getDecl()->getBeginLoc());
      if (sources.isWrittenInMainFile(boundLoc))
        item["bound_decl_offset"] = static_cast<int64_t>(sources.getFileOffset(boundLoc));
    }
    const auto expansion = sources.getExpansionLoc(bound->getBeginLoc());
    const auto spelling = sources.getSpellingLoc(bound->getBeginLoc());
    if (expansion != spelling) {
      item["unsupported_macro_bound"] = true;
    } else if (auto payload = boundExprJson(bound, sources)) {
      item["bound_expr"] = std::move(*payload);
    } else {
      item["unsupported_bound_kind"] = bound->getStmtClassName();
    }
    if (boundHasDivisionByZero(bound)) item["unsupported_bound_division_by_zero"] = true;
    if (boundReadsIndeterminate(bound)) item["unsupported_indeterminate_bound"] = true;
    if (nestedBoundHasWrite(type)) item["unsupported_nested_vla_bound"] = true;
    records.push_back(std::move(item));
  }

  bool VisitTypedefNameDecl(clang::TypedefNameDecl *decl) {
    if (decl->isImplicit()) return true;
    if (const auto *array = findVariableArray(decl->getUnderlyingType()); array &&
        boundHasWrite(array->getSizeExpr()))
      emitVlaDecl(decl->getUnderlyingType(), decl->getBeginLoc(), decl->getEndLoc(), false, true);
    else if (findVariableArray(decl->getUnderlyingType()))
      emitVlaDecl(decl->getUnderlyingType(), decl->getBeginLoc(), decl->getEndLoc(), false, true);
    return true;
  }

  bool VisitCStyleCastExpr(clang::CStyleCastExpr *expr) {
    if (findVariableArray(expr->getType()))
      emitVlaDecl(expr->getType(), expr->getBeginLoc(), expr->getEndLoc(), true, false,
                  castNeedsContainment(expr));
    return true;
  }

  bool VisitCompoundLiteralExpr(clang::CompoundLiteralExpr *expr) {
    if (findVariableArray(expr->getType())) {
      llvm::json::Object item{{"kind", "TypeLayout"}, {"offset", static_cast<int64_t>(0)},
                              {"token_length", static_cast<int64_t>(1)},
                              {"type", expr->getType().getAsString()}, {"size_bytes", 0},
                              {"alignment_bytes", 1}, {"unsupported_vla_compound_literal", true}};
      records.push_back(std::move(item));
      return true;
    }
    emitTypeLayout(expr->getType(), expr->getBeginLoc(), expr->getEndLoc());
    return true;
  }

};

class Consumer : public clang::ASTConsumer {
public:
  void HandleTranslationUnit(clang::ASTContext &context) override {
    Visitor visitor;
    visitor.context = &context;
    if (!visitor.TraverseDecl(context.getTranslationUnitDecl())) return;
    llvm::outs() << llvm::json::Value(std::move(visitor.records)) << "\n";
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
          "record layout probe accepts no plugin arguments");
      compiler.getDiagnostics().Report(id);
      return false;
    }
    const std::string expected = "clang version " CLANG_VERSION_STRING;
    const std::string runtime = clang::getClangFullVersion();
    if (runtime != expected &&
        !llvm::StringRef(runtime).starts_with(expected + " ")) {
      auto id = compiler.getDiagnostics().getCustomDiagID(
          clang::DiagnosticsEngine::Error,
          "record layout probe header/runtime version mismatch");
      compiler.getDiagnostics().Report(id);
      return false;
    }
    return true;
  }
  ActionType getActionType() override { return ReplaceAction; }
};

clang::FrontendPluginRegistry::Add<Action> registration(
    "lean-c-record-layout", "emit parser-native record layouts");
} // namespace
