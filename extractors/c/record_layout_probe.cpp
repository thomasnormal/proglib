// Parser-native record-layout observations for the C extractor.
//
// ASTRecordLayout is Clang's own target/profile answer.  This probe reports
// it verbatim and emits a parser traversal ordinal for each complete
// RecordDecl. The extractor joins that ordinal to the AST node identity,
// never by a type spelling or a fabricated address. It is an observation
// instrument; it does not
// make aggregate semantics live in Lean.
#include "clang/AST/ASTConsumer.h"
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
    const auto offset = sources.isWrittenInMainFile(loc)
                            ? sources.getFileOffset(loc)
                            : 0;
    return llvm::json::Object{{"kind", "DeclRefExpr"},
                              {"decl_offset", static_cast<int64_t>(offset)},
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

class Visitor : public clang::RecursiveASTVisitor<Visitor> {
public:
  llvm::json::Array records;
  const clang::ASTContext *context = nullptr;
  unsigned recordIndex = 0;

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
    return nullptr;
  }

  void emitTypeLayout(clang::QualType type, clang::SourceLocation beginLoc,
                      clang::SourceLocation endLoc) {
    const auto &sources = context->getSourceManager();
    const auto loc = sources.getExpansionLoc(beginLoc);
    if (!sources.isWrittenInMainFile(loc) || type->isIncompleteType()) return;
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
      if (const auto *variable = llvm::dyn_cast<clang::VariableArrayType>(
              type.getTypePtrOrNull())) {
        const auto *boundExpr = variable->getSizeExpr()->IgnoreParenImpCasts();
        if (auto boundPayload = boundExprJson(boundExpr, sources))
          item["bound_expr"] = std::move(*boundPayload);
        if (const auto *bound = llvm::dyn_cast<clang::DeclRefExpr>(boundExpr)) {
          const auto boundLoc = sources.getExpansionLoc(bound->getDecl()->getBeginLoc());
          if (sources.isWrittenInMainFile(boundLoc))
            item["bound_decl_offset"] =
                static_cast<int64_t>(sources.getFileOffset(boundLoc));
        }
      }
    }
    records.push_back(std::move(item));
  }

  bool VisitRecordDecl(clang::RecordDecl *record) {
    const unsigned recordOrdinal = recordIndex++;
    if (!record->isCompleteDefinition()) return true;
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

  bool VisitEnumConstantDecl(clang::EnumConstantDecl *constant) {
    const auto &sources = context->getSourceManager();
    const auto loc = sources.getExpansionLoc(constant->getBeginLoc());
    if (!sources.isWrittenInMainFile(loc)) return true;
    records.push_back(llvm::json::Object{
        {"kind", "EnumValue"},
        {"offset", static_cast<int64_t>(sources.getFileOffset(loc))},
        {"value", static_cast<int64_t>(constant->getInitVal().getSExtValue())}});
    return true;
  }

  bool VisitVarDecl(clang::VarDecl *decl) {
    if (decl->isImplicit() || llvm::isa<clang::ParmVarDecl>(decl)) return true;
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
      emitVlaDecl(decl->getType(), decl->getBeginLoc(), decl->getEndLoc());
      return true;
    }
    emitTypeLayout(decl->getType(), decl->getBeginLoc(), decl->getEndLoc());
    return true;
  }

  bool VisitParmVarDecl(clang::ParmVarDecl *decl) {
    if (decl->isImplicit()) return true;
    const auto *array = findVariableArray(decl->getOriginalType());
    if (!array) return true;
    const auto &sources = context->getSourceManager();
    const auto loc = sources.getExpansionLoc(decl->getBeginLoc());
    if (!sources.isWrittenInMainFile(loc)) return true;
    const auto end = clang::Lexer::getLocForEndOfToken(
        sources.getExpansionLoc(decl->getEndLoc()), 0, sources,
        clang::LangOptions());
    const auto begin = sources.getFileOffset(loc);
    const auto finish = end.isValid() ? sources.getFileOffset(end) : begin;
    llvm::json::Object item{
        {"kind", "TypeLayout"}, {"offset", static_cast<int64_t>(begin)},
        {"token_length", static_cast<int64_t>(finish - begin)},
        {"type", decl->getOriginalType().getAsString()}, {"size_bytes", 0},
        {"alignment_bytes", 1}};
    if (!array->getSizeExpr()) {
      item["unsupported_vla"] = true;
      records.push_back(std::move(item));
      return true;
    }
    if (auto payload = boundExprJson(
            array->getSizeExpr()->IgnoreParenImpCasts(), sources))
      item["bound_expr"] = std::move(*payload);
    records.push_back(std::move(item));
    return true;
  }

  void emitVlaDecl(clang::QualType type, clang::SourceLocation beginLoc,
                   clang::SourceLocation endLoc, bool pureCast = false) {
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
    const auto *bound = array->getSizeExpr()->IgnoreParenImpCasts();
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
    if (pureCast && !boundHasWrite(bound))
      item["unsupported_pure_bound_cast"] = true;
    records.push_back(std::move(item));
  }

  bool VisitTypedefNameDecl(clang::TypedefNameDecl *decl) {
    if (decl->isImplicit()) return true;
    if (const auto *array = findVariableArray(decl->getUnderlyingType()); array &&
        boundHasWrite(array->getSizeExpr()))
      emitVlaDecl(decl->getUnderlyingType(), decl->getBeginLoc(), decl->getEndLoc());
    return true;
  }

  bool VisitCStyleCastExpr(clang::CStyleCastExpr *expr) {
    if (findVariableArray(expr->getType()))
      emitVlaDecl(expr->getType(), expr->getBeginLoc(), expr->getEndLoc(), true);
    return true;
  }

  bool VisitCompoundLiteralExpr(clang::CompoundLiteralExpr *expr) {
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
