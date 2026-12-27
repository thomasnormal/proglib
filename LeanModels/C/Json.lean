import Lean
import LeanModels.C.Ast

/-!
# `c-0.1` envelope ingestion (`LeanModels.C`)

Parses the envelope of `docs/c-envelope-schema.md` from `Lean.Json` into
the types of `Ast.lean`. All parsers are pure and return
`Except String _`; malformed or unknown input yields a descriptive
`.error`, never a panic.

Entry points: `parseEnvelope : Lean.Json → Except String Envelope` and
`parseEnvelopeString : String → Except String Envelope`.

**This lane defines its own helpers rather than importing the Python
lane's.** `LeanModels/C/` is a SIBLING of `LeanModels/Python/`, never a
client of it (`docs/c-tier-charter.md` §2.1) — the two share the
project's covenant and its instruments, not its values. The helpers below
are twenty lines; coupling the two tiers to save them would be trading a
structural decision for a rounding error.

Notes:
* Field names match the schema exactly (`schema_version`, `profile_id`,
  `translation_unit`, `c_kind`, `end_line`, …).
* the full `frontend.version` is retained and checked against the pinned
  compiler identity. `profile_id` is retained because the profile is an INPUT
  to the AST, so a mismatch has to be refusable downstream.
* An unknown `kind` is NOT an error — the extractor has already turned it
  into an `Unsupported` leaf, and this reproduces that faithfully. An
  unknown kind arriving here anyway means the extractor and the ingester
  disagree about the vocabulary, which IS an error and says so.
-/

namespace LeanModels.C

open Lean (Json)

/-! ## Helpers -/

/-- Prefix an error with the context it happened in. -/
def withCtx (ctx : String) (r : Except String α) : Except String α :=
  match r with
  | .ok a => .ok a
  | .error e => .error s!"{ctx}: {e}"

/-- A required field. -/
def getField (j : Json) (name : String) : Except String Json :=
  match j.getObjVal? name with
  | .ok v => .ok v
  | .error _ => .error s!"missing field '{name}'"

/-- A required string field. -/
def getStr (j : Json) (name : String) : Except String String := do
  let v ← getField j name
  withCtx s!"field '{name}'" v.getStr?

/-- A required natural-number field. -/
def getNat (j : Json) (name : String) : Except String Nat := do
  let v ← getField j name
  withCtx s!"field '{name}'" v.getNat?

/-- A field that may be JSON `null` or absent. -/
def getOptStr (j : Json) (name : String) : Except String (Option String) :=
  match j.getObjVal? name with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok v => withCtx s!"field '{name}'" (some <$> v.getStr?)

def getOptNat (j : Json) (name : String) : Except String (Option Nat) :=
  match j.getObjVal? name with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok v => withCtx s!"field '{name}'" (some <$> v.getNat?)

def getOptNatList (j : Json) (name : String) : Except String (Option (List Nat)) :=
  match j.getObjVal? name with
  | .error _ | .ok .null => .ok none
  | .ok (.arr values) => do
      let result ← values.toList.mapM (fun v => withCtx s!"field '{name}'" v.getNat?)
      pure (some result)
  | .ok _ => .error s!"field '{name}' is not an array"

/-- A required array field, as a list. -/
def getArr (j : Json) (name : String) : Except String (List Json) := do
  match ← getField j name with
  | .arr a => return a.toList
  | _ => throw s!"field '{name}' is not an array"

/-- A field that is either a node or JSON `null`/absent. -/
def getOptNode (j : Json) (name : String) : Option Json :=
  match j.getObjVal? name with
  | .error _ => none
  | .ok .null => none
  | .ok v => some v

def getOptFieldName (j : Json) : Except String (Option String) :=
  match j.getObjVal? "field" with
  | .error _ | .ok .null => .ok none
  | .ok v =>
      match v with
      | .str s => .ok (some s)
      | _ =>
          match v.getObjValAs? String "name" with
          | .ok s => .ok (some s)
          | .error e => .error e

def getFrontendVersion (j : Json) : Except String String := do
  let frontend ← getField j "frontend"
  withCtx "field 'frontend'" (getStr frontend "version")

def getBool (j : Json) (name : String) : Except String Bool :=
  match j.getObjVal? name with
  | .error _ => .ok false
  | .ok .null => .ok false
  | .ok v => withCtx s!"field '{name}'" v.getBool?

def getRecordLayoutField (j : Json) : Except String RecordLayoutField := do
  withCtx "record layout field" do
    return ({ name := ← getStr j "name"
              offsetBits := ← getNat j "offset_bits"
              bitfield := ← getBool j "bitfield"
              incompleteArray := ← getBool j "incomplete_array"
              widthBits := ← getOptNat j "width_bits" } : RecordLayoutField)

def getRecordLayout (j : Json) : Except String RecordLayout := do
  withCtx "record layout" do
    let fields ← (← getArr j "fields").mapM getRecordLayoutField
    return ({ offset := ← getNat j "offset"
              tokenLength := ← getNat j "token_length"
              name := ← getStr j "name"
              tagKind := ← getStr j "tag_kind"
              sizeBytes := ← getNat j "size_bytes"
              alignmentBytes := ← getNat j "alignment_bytes"
              fields := fields } : RecordLayout)

def getOptRecordLayout (j : Json) : Except String (Option RecordLayout) :=
  match getOptNode j "record_layout" with
  | none => .ok none
  | some value => some <$> getRecordLayout value

def getDirectBase (j : Json) : Except String DirectBase := withCtx "direct base" do
  return { declaration := (← getOptStr j "base_decl_id").map DeclarationId.mk
           ty := ← getStr j "type"
           access := ← getStr j "access"
           writtenAccess := ← getStr j "written_access"
           virtual := ← getBool j "virtual" }

def getOptDirectBases (j : Json) : Except String (List DirectBase) :=
  match getOptNode j "bases" with
  | none => .ok []
  | some value => do
      let xs ← value.getArr?
      xs.toList.mapM getDirectBase

/-! ## Spans and types -/

def parseSpan (j : Json) : Except String CSpan :=
  withCtx "span" do
    -- `col`/`end_col` are OPTIONAL: absent and `null` are the same absence,
    -- which is the reading `getOptNat` already gives the macro fields.
    return { line := ← getNat j "line", offset := ← getOptNat j "offset"
             col := ← getOptNat j "col"
             endLine := ← getNat j "end_line", endOffset := ← getOptNat j "end_offset"
             endCol := ← getOptNat j "end_col"
             macroLine := ← (match getOptNode j "macro" with
                             | none => pure none
                             | some m => getOptNat m "line")
             macroCol := ← (match getOptNode j "macro" with
                            | none => pure none
                            | some m => getOptNat m "col") }

/-- The span of a node, read from its `"span"` field. -/
def nodeSpan (j : Json) : Except String CSpan := do
  parseSpan (← getField j "span")

partial def parseTypeNode (j : Json) : Except String TypeNode := do
  let kind ← getStr j "kind"
  withCtx kind do
    let declId : Except String (Option DeclarationId) :=
      match getOptNode j "decl" with
      | none => pure none
      | some d => do
          let rawId ← getOptStr d "id"
          pure (rawId.map DeclarationId.mk)
    let inner : Except String TypeNode := match getOptNode j "inner" with
      | none => .ok (.unsupported kind "missing inner")
      | some v => parseTypeNode v
    match kind with
    | "BuiltinType" => return .builtin (← getStr j "name")
    | "PointerType" => return .pointer (← inner)
    | "ConstantArrayType" => return .array (← inner) (some (← getNat j "size"))
    | "IncompleteArrayType" | "VariableArrayType" | "DependentSizedArrayType" =>
        return .array (← inner) none
    | "ParenType" => return .paren (← inner)
    | "ElaboratedType" => return .elaborated (← inner)
    | "QualifiedType" =>
        return .qualified (← getBool j "const") (← getBool j "volatile") (← inner)
    | "RecordType" => return .record (← declId) (← getStr j "type")
    | "EnumType" => return .enumeration (← declId) (← getStr j "type")
    | "TypedefType" => return .typedefRef (← declId) (← getStr j "type")
    | "FunctionProtoType" =>
        let ret ← match getOptNode j "ret" with
          | none => throw "missing 'ret'"
          | some v => parseTypeNode v
        let ps ← (← getArr j "params").mapM parseTypeNode
        return .funcProto ret ps (← getBool j "variadic")
    | "Unsupported" =>
        return .unsupported (← getStr j "c_kind") (← getStr j "text")
    | other => throw s!"unknown type kind {other.quote}"

/-! ## Expressions -/

partial def parseStructuredQualType (j : Json) : Except String LeanModels.Clang.QualType := do
  let kind ← getStr j "kind"
  withCtx s!"structured type {kind}" do
    match kind with
    | "builtin_function" => .ok .builtinFunction
    | "builtin" =>
        let name ← getStr j "name"
        if name == "void" then .ok .void
        else match LeanModels.Clang.CBuiltin.ofName name with
        | some kind => .ok (.cBuiltinKind kind)
        | none => .error s!"unsupported C builtin QualType {name.quote}"
    | "pointer" => .ok (.pointer (← parseStructuredQualType (← getField j "pointee")))
    | "lvalue_reference" =>
        .ok (.lvalueReference (← parseStructuredQualType (← getField j "referent")))
    | "rvalue_reference" =>
        .ok (.rvalueReference (← parseStructuredQualType (← getField j "referent")))
    | "array" =>
        .ok (.array (← parseStructuredQualType (← getField j "element"))
          (← getOptNat j "extent"))
    | "qualified" =>
        .ok (.qualified (← getBool j "const") (← getBool j "volatile")
          (← parseStructuredQualType (← getField j "base")))
    | "restrict" =>
        .ok (.restrictQualified (← parseStructuredQualType (← getField j "base")))
    | "function" =>
        let params ← (← getArr j "parameters").mapM parseStructuredQualType
        .ok (.function (← parseStructuredQualType (← getField j "result"))
          params (← getBool j "variadic"))
    | "record" => .ok (.record (← structuredDeclaration j))
    | "enumeration" =>
        let declaration ← structuredDeclaration j
        match getOptNode j "underlying" with
        | some underlying =>
            let name ← getStr underlying "name"
            match LeanModels.Clang.CBuiltin.ofName name with
            | some kind => .ok (.enumerationWithUnderlying declaration kind)
            | none => .ok (.enumeration declaration)
        | none => .ok (.enumeration declaration)
    | "typedef" => .ok (.typedefRef (← structuredDeclaration j))
    | "unsupported" =>
        .ok (.cBuiltin ("unsupported QualType: " ++ (← getStr j "reason")))
    | other => .error s!"unknown structured QualType kind {other.quote}"
where
  structuredDeclaration (j : Json) : Except String LeanModels.Clang.DeclarationHandle := do
    let raw ← getField j "declaration"
    let id ← getStr raw "id"
    pure {value := id}

def parseStructuredType (j : Json) : Except String StructuredType := withCtx "structured_type" do
  return { declaration := DeclarationId.mk (← getStr j "decl_id")
           type := ← parseStructuredQualType (← getField j "type") }

def parseOptStructuredQualType (j : Json) (name : String) : Except String (Option LeanModels.Clang.QualType) :=
  match getOptNode j name with
  | none => .ok none
  | some value => some <$> parseStructuredQualType value

/-- Declaration nodes are admitted only when the approved Clang structured
type observation is present.  A missing observation is an ingestion failure,
so no declaration semantics can fall back to a type spelling. -/
def parseRequiredStructuredQualType (j : Json) (name : String) :
    Except String (Option LeanModels.Clang.QualType) :=
  do
    match ← parseOptStructuredQualType j name with
    | some type => pure (some type)
    | none => throw s!"missing parser-native structured type '{name}'"


partial def parseVlaBound (j : Json) : Except String VlaBound := do
  let kind ← getStr j "kind"
  let ty ← getStr j "type"
  match kind with
  | "IntegerLiteral" => pure (.literal (← getStr j "value") ty)
  | "DeclRefExpr" => pure (.declRef ((← getOptStr j "decl_id").map DeclarationId.mk)
      (← getStr j "name") ty)
  | "UnaryOperator" => pure (.unary (← getStr j "op") (← getBool j "postfix")
      (← parseVlaBound (← getField j "sub")) ty)
  | "BinaryOperator" => pure (.binary (← getStr j "op")
      (← parseVlaBound (← getField j "lhs")) (← parseVlaBound (← getField j "rhs")) ty)
  | "ConditionalOperator" => pure (.cond
      (← parseVlaBound (← getField j "cond"))
      (← parseVlaBound (← getField j "then"))
      (← parseVlaBound (← getField j "else")) ty)
  | "ParenExpr" => pure (.paren (← parseVlaBound (← getField j "sub")) ty)
  | "MemberExpr" => pure (.member (← parseVlaBound (← getField j "base"))
      (← getStr j "member") (← getBool j "arrow") ty
      ((← getOptStr j "member_decl_id").map DeclarationId.mk)
      ((← getOptStr j "record_decl_id").map DeclarationId.mk))
  | "ImplicitCastExpr" => pure (.cast (← getStr j "cast")
      (← parseVlaBound (← getField j "sub")) ty)
  | "CStyleCastExpr" =>
      let sub ← parseVlaBound (← getField j "sub")
      match ← getOptNat j "cast_bits", ← getOptNat j "cast_signed" with
      | some bits, some signed => pure (.castTo (← getStr j "cast") sub (signed != 0) bits ty)
      | _, _ => pure (.cast (← getStr j "cast") sub ty)
  | "CallExpr" => pure (.call (← getStr j "callee") ty)
  | _ => throw s!"unsupported parser VLA bound node '{kind}'"


partial def parseExpr (j : Json) : Except String Expr := do
  let kind ← getStr j "kind"
  withCtx kind do
    let span ← nodeSpan j
    let ty : Except String String := getStr j "type"
    let structuredType ←
      if kind == "Unsupported" then
        pure none
      else
        parseRequiredStructuredQualType j "structured_type"
    let sub (n : String) : Except String Expr := match getOptNode j n with
      | none => .error s!"missing '{n}'"
      | some v => parseExpr v
    let optSub (n : String) : Except String (Option Expr) :=
      match getOptNode j n with
      | none => .ok none
      | some v => some <$> parseExpr v
    match kind with
    | "IntegerLiteral" => return .intLit (← getStr j "value") (← ty) span structuredType
    | "CharacterLiteral" =>
        -- clang gives the code point as a NUMBER; keep the decimal spelling.
        let v ← getField j "value"
        return .charLit (match v with
                         | .num n => toString n
                         | _ => v.compress) (← ty) span structuredType
    | "StringLiteral" =>
        let value ← getStr j "value"
        let decoded ← getOptNatList j "decoded_bytes"
        let typ ← ty
        return .strLit value decoded typ span structuredType
    | "PredefinedExpr" =>
        return .predefined (← getStr j "name") (← getStr j "value")
          (← getOptNatList j "decoded_bytes") (← ty) span structuredType
    | "FloatingLiteral" =>
        let v ← getField j "value"
        let bitsHex ← getOptStr j "float_bits_hex"
        let bitWidth ← getOptNat j "float_bit_width"
        return .floatLit (match v with
                          | .str s => s
                          | .num n => toString n
                          | _ => v.compress) bitsHex bitWidth (← ty) span structuredType
    | "CXXBoolLiteralExpr" =>
        return .boolLit (← getBool j "value") (← ty) span structuredType
    | "CXXNullPtrLiteralExpr" =>
        return .nullPtrLit (← ty) span structuredType
    | "GenericSelectionExpr" =>
        let selected ← sub "selected"
        let associations ← (← getArr j "associations").mapM fun row => do
          let selected ← getBool row "selected"
          let value ← match row.getObjVal? "value" with
            | .ok value => parseExpr value
            | .error error => .error error
          pure (selected, value)
        return .genericSelection (← sub "control") selected associations (← ty) span structuredType
    | "ChooseExpr" =>
        return .choose (← sub "cond") (← sub "then") (← sub "else") (← ty) span structuredType
    | "DeclRefExpr" =>
        let id ← getOptStr j "decl_id"
        return .declRef (id.map DeclarationId.mk) (← getStr j "name")
          (← getStr j "decl_kind") (← ty) span structuredType
    | "CXXThisExpr" => return .thisExpr (← ty) span structuredType
    | "MemberExpr" =>
        return .member (← sub "base") (← getStr j "member")
          (← getBool j "arrow") (← ty) span
          ((← getOptStr j "member_decl_id").map DeclarationId.mk)
          ((← getOptStr j "record_decl_id").map DeclarationId.mk) structuredType
    | "ArraySubscriptExpr" =>
        return .index (← sub "base") (← sub "index") (← ty) span structuredType
    | "CallExpr" =>
        return .call (← sub "callee")
          (← (← getArr j "args").mapM parseExpr) (← ty) span structuredType
    | "CXXMemberCallExpr" =>
        return .memberCall (← sub "callee")
          (← (← getArr j "args").mapM parseExpr) (← ty) span structuredType
    | "CXXOperatorCallExpr" =>
        return .operatorCall (← getStr j "operator") (← sub "callee")
          (← sub "receiver") (← (← getArr j "args").mapM parseExpr)
          (← ty) span structuredType
    | "BinaryOperator" =>
        return .binop (← getStr j "op") (← sub "lhs") (← sub "rhs") (← ty) span structuredType
    | "CompoundAssignOperator" =>
        return .compoundAssign (← getStr j "op") (← sub "lhs") (← sub "rhs")
          (← getStr j "compute_lhs_type") (← getStr j "compute_result_type")
          (← ty) span structuredType
          (← parseOptStructuredQualType j "structured_compute_lhs_type")
          (← parseOptStructuredQualType j "structured_compute_result_type")
    | "UnaryOperator" =>
        return .unop (← getStr j "op") (← sub "sub") (← getBool j "postfix")
          (← ty) span structuredType
    | "ConditionalOperator" =>
        return .cond (← sub "cond") (← sub "then") (← sub "else") (← ty) span structuredType
    | "ParenExpr" => return .paren (← sub "sub") (← ty) span structuredType
    | "ExprWithCleanups" =>
        return .exprWithCleanups (← sub "sub") (← ty) span structuredType
    | "MaterializeTemporaryExpr" =>
        return .materializeTemporary (← sub "sub") (← ty) span structuredType
    | "CXXConstructExpr" =>
        return .construct (← (← getArr j "args").mapM parseExpr)
          (← getStr j "ctor_type") (← ty) span structuredType
    | "CXXDefaultInitExpr" =>
        return .defaultInit (← sub "sub") (← ty) span structuredType
    | "CXXStaticCastExpr" =>
        return .cppCast (← getStr j "cast") (← sub "sub") (← ty) span structuredType false
    | "CXXFunctionalCastExpr" =>
        return .cppCast (← getStr j "cast") (← sub "sub") (← ty) span structuredType true
    | "ImplicitCastExpr" =>
        return .implicitCast (← getStr j "cast") (← sub "sub") (← ty) span structuredType
    | "CStyleCastExpr" =>
        return .cast (← getStr j "cast") (← sub "sub") (← ty) span structuredType
    | "InitListExpr" =>
        let inits ← (← getArr j "inits").mapM parseExpr
        let field ← getOptFieldName j
        -- This field is mandatory: legacy c-0.1 envelopes silently dropped
        -- positional fillers, so accepting an absent field can change a program.
        let overridden ← getBool j "overridden_initializers"
        match ← getField j "array_filler" with
        | .null => return .initList inits field overridden (← ty) span structuredType
        | .arr filler => return .arrayInitList inits (← filler.toList.mapM parseExpr) field overridden (← ty) span structuredType
        | _ => throw "field 'array_filler' is not an array or null"
    | "DesignatedInitUpdateExpr" =>
        return .designatedUpdate (← sub "base") (← sub "update") (← ty) span structuredType
    | "ImplicitValueInitExpr" => return .implicitValueInit (← ty) span structuredType
    | "CompoundLiteralExpr" => return .compoundLit (← sub "init") (← ty) span structuredType
    | "UnaryExprOrTypeTraitExpr" =>
        let structuredArgType ← match getOptNode j "structured_arg_type" with
          | none => pure none
          | some value => some <$> parseStructuredQualType value
        let boundExpressions ← match getOptNode j "bound_exprs" with
          | none => pure []
          | some value => (← value.getArr?).toList.mapM parseVlaBound
        return .typeTrait (← getStr j "trait") (← getOptStr j "arg_type")
          (← optSub "sub") (← match getOptNode j "bound_expr" with
            | none => pure none
            | some value => some <$> parseVlaBound value)
          boundExpressions (← ty) span structuredArgType
          (← getOptNat j "operand_size_bytes") (← getOptNat j "operand_alignment_bytes")
          structuredType
    | "ConstantExpr" =>
        let value? ← getOptStr j "value"
        match value? with
        | some value => return .constExpr value (← optSub "sub") (← ty) span structuredType
        | none =>
            -- Clang omits the folded spelling for pointer constants such as
            -- `&gs1`, but retains the parser expression that carries their
            -- value. Preserve that child; the semantics does not consult a
            -- fabricated diagnostic value when the child is present.
            match ← optSub "sub" with
            | some sub => return .constExpr "" (some sub) (← ty) span structuredType
            | none => return .unsupported "ConstantExpr" "unfolded constant expression" span
    | "VAArgExpr" =>
        return .vaArg (← sub "ap") (← ty) span structuredType
    | "OffsetOfExpr" =>
        return .offsetOf (← ty) span (← getOptNat j "offset_bytes") structuredType
    | "StmtExpr" =>
        let body ← match ← getField j "body" with
          | .null => pure none
          | .arr values => some <$> values.toList.mapM parseExpr
          | _ => throw "field 'body' is not an array or null"
        return .stmtExpr body (← ty) span structuredType
    | "Unsupported" =>
        return .unsupported (← getStr j "c_kind") (← getStr j "text") span
    | other =>
        -- The extractor is supposed to have refused this already.  If one
        -- arrives, the two halves disagree about the vocabulary, and that
        -- is a defect rather than an unsupported program.
        throw s!"unknown expression kind {other.quote} (the extractor should \
have emitted an Unsupported leaf; extractor and ingester disagree)"



/-! ## Declarations and statements -/

partial def parseDecl (j : Json) : Except String Decl := do
  let kind ← getStr j "kind"
  withCtx kind do
    let span ← nodeSpan j
    match kind with
    | "FunctionDecl" =>
        let id ← getOptStr j "decl_id"
        let params ← (← getArr j "params").mapM parseDecl
        return .functionProto (id.map DeclarationId.mk) (← getStr j "name")
          (← getStr j "type") params (← getBool j "variadic") span
    | "VarDecl" =>
        let id ← getOptStr j "decl_id"
        return .var (id.map DeclarationId.mk) (← getStr j "name") (← getStr j "type")
          (← getOptStr j "storage")
          (← match getOptNode j "init" with
              | none => pure none
              | some v => some <$> parseExpr v)
          ((← getOptStr j "record_decl_id").map DeclarationId.mk)
          (← getBool j "va_list") span (← parseRequiredStructuredQualType j "structured_type")
          ((← getOptStr j "previous_decl").map DeclarationId.mk)
    -- `name` is OPTIONAL (§6.7.6.3): absent and `null` are one absence.
    | "ParmVarDecl" =>
        let id ← getOptStr j "decl_id"
        let name ← getOptStr j "name"
        let structuredType ← match name with
          | some _ => parseRequiredStructuredQualType j "structured_type"
          | none => parseOptStructuredQualType j "structured_type"
        return .param (id.map DeclarationId.mk) name
          (← getStr j "type") (← getBool j "va_list") span structuredType
    | "FieldDecl" =>
        return .field (← getOptStr j "name") (← getStr j "type") (← getOptNat j "bits")
          ((← getOptStr j "decl_id").map DeclarationId.mk)
          ((← getOptStr j "record_decl_id").map DeclarationId.mk) span
          (← parseRequiredStructuredQualType j "structured_type")
    | "RecordDecl" | "CXXRecordDecl" =>
        return .record ((← getOptStr j "decl_id").map DeclarationId.mk) (← getOptStr j "name")
          (← (← getArr j "fields").mapM parseDecl) (← getOptDirectBases j)
          (← getOptRecordLayout j) span
          (← parseOptStructuredQualType j "structured_type")
    | "TypedefDecl" =>
        return .typedef ((← getOptStr j "decl_id").map DeclarationId.mk)
          (← getStr j "name") (← getStr j "type")
          (← match getOptNode j "underlying" with
              | none => pure none
              | some v => some <$> parseTypeNode v) span
          (← parseRequiredStructuredQualType j "structured_type")
    | "EnumDecl" =>
        return .enum (← getOptStr j "name")
          (← (← getArr j "constants").mapM parseDecl) span
          (← parseOptStructuredQualType j "structured_type")
    | "EnumConstantDecl" =>
        -- `value` is OPTIONAL: clang does not always fold one.
        let id ← getOptStr j "decl_id"
        return .enumConst (id.map DeclarationId.mk) (← getStr j "name")
          (← getOptStr j "value") span
          (← parseRequiredStructuredQualType j "structured_type")
    | "EmptyDecl" => return .empty span
    | "Unsupported" =>
        return .unsupported (← getStr j "c_kind") (← getStr j "text") span
    | other => return .unsupported other "unmodeled declaration" span

partial def parseStmt (j : Json) : Except String Stmt := do
  let kind ← getStr j "kind"
  withCtx kind do
    let span ← nodeSpan j
    let stmt (n : String) : Except String Stmt := match getOptNode j n with
      | none => .error s!"missing '{n}'"
      | some v => parseStmt v
    let optStmt (n : String) : Except String (Option Stmt) :=
      match getOptNode j n with
      | none => .ok none
      | some v => some <$> parseStmt v
    let expr (n : String) : Except String Expr := match getOptNode j n with
      | none => .error s!"missing '{n}'"
      | some v => parseExpr v
    let optExpr (n : String) : Except String (Option Expr) :=
      match getOptNode j n with
      | none => .ok none
      | some v => some <$> parseExpr v
    match kind with
    | "CompoundStmt" =>
        return .compound (← (← getArr j "body").mapM parseStmt) span
    | "DeclStmt" => return .decl (← (← getArr j "decls").mapM parseDecl) span
    | "IfStmt" =>
        return .ifS (← expr "cond") (← stmt "then") (← optStmt "else") span
    | "ForStmt" =>
        return .forS (← optStmt "init") (← optExpr "cond") (← optExpr "inc")
          (← stmt "body") span
    | "WhileStmt" => return .whileS (← expr "cond") (← stmt "body") span
    | "DoStmt" => return .doS (← stmt "body") (← expr "cond") span
    | "ReturnStmt" => return .ret (← optExpr "value") span
    | "BreakStmt" => return .breakS span
    | "ContinueStmt" => return .continueS span
    | "NullStmt" => return .nullStmt span
    | "SwitchStmt" => return .switchS (← expr "cond") (← stmt "body") span
    | "CaseStmt" =>
        if (← getBool j "gnu_range") then
          return .caseRange (← expr "lo") (← expr "hi") (← stmt "body") span
        else
          match expr "value" with
          | .ok value => return .caseS value (← stmt "body") span
          | .error reason => return .unsupported "CaseStmt" reason span
    | "DefaultStmt" => return .defaultS (← stmt "body") span
    | "GotoStmt" => return .goto (← getStr j "label") span
    | "LabelStmt" => return .label (← getStr j "label") (← stmt "body") span
    | "AttributedStmt" =>
        return .attributed (← (← getArr j "attrs").mapM (fun v => v.getStr?))
          (← stmt "body") span
    | "Unsupported" =>
        return .unsupported (← getStr j "c_kind") (← getStr j "text") span
    | _ =>
        -- Anything else in statement position is an EXPRESSION statement:
        -- clang puts the expression there directly, with no wrapper node.
        return .expr (← parseExpr j) span

/-! ## The envelope -/

def parseFunctionDefn (j : Json) : Except String FunctionDefn :=
  withCtx "FunctionDecl" do
    let id ← getOptStr j "decl_id"
    let body ← match getOptNode j "body" with
      | none => pure none
      | some v => some <$> parseStmt v
    let structuredType ← match body with
      | some _ => parseRequiredStructuredQualType j "structured_type"
      | none => parseOptStructuredQualType j "structured_type"
    return { id := id.map DeclarationId.mk, name := ← getStr j "name", ty := ← getStr j "type"
             structuredType := structuredType
             previousDecl := (← getOptStr j "previous_decl").map DeclarationId.mk
             storage := ← getOptStr j "storage"
             params := ← (← getArr j "params").mapM parseDecl
             variadic := ← getBool j "variadic"
             constexpr := ← getBool j "constexpr"
             method := ((← getStr j "kind") == "CXXMethodDecl" &&
               (← getOptStr j "storage") != some "static") ||
               (← getStr j "kind") == "CXXConstructorDecl"
             constructor := (← getStr j "kind") == "CXXConstructorDecl"
             owner := (← getOptStr j "owner_decl_id").map DeclarationId.mk
             ctorInitializers := ← match getOptNode j "ctor_initializers" with
               | none => pure []
               | some value => (← value.getArr?).toList.mapM fun row => do
                   let field ← getStr row "field"
                   let value ← match row.getObjVal? "value" with
                     | .ok value => parseExpr value
                     | .error error => .error error
                   pure (field, value)
             attributes := ← match getOptNode j "attributes" with
               | none => pure []
               | some value => (← value.getArr?).toList.mapM (·.getStr?)
             body := body
             span := ← nodeSpan j }

partial def parseTopLevel (j : Json) : Except String TopLevel := do
  match ← getStr j "kind" with
  | "FunctionDecl" => return .fn (← parseFunctionDefn j)
  | "CXXMethodDecl" | "CXXConstructorDecl" => return .fn (← parseFunctionDefn j)
  | "NamespaceDecl" =>
      return .namespace (← getOptStr j "name")
        (← (← getArr j "decls").mapM parseTopLevel)
  | _ => return .decl (← parseDecl j)

def parseDefinitionRegistryEntry (j : Json) : Except String FunctionDefn := do
  match ← parseTopLevel j with
  | .fn f =>
      unless f.body.isSome do
        throw "definition_registry contains a declaration without a body"
      pure f
  | .decl _ | .namespace _ _ => throw "definition_registry contains a non-function declaration"

def parseExternal (j : Json) : Except String External :=
  withCtx "external" do
    return { name := ← getStr j "name", ty := ← getOptStr j "type" }

def parseTypeLayout (j : Json) : Except String TypeLayout := withCtx "type_layout" do
  let boundExpression ← match getOptNode j "bound_expr" with
    | none => pure none
    | some value => some <$> parseVlaBound value
  let boundExpressions ← match getOptNode j "bound_exprs" with
    | none => pure []
    | some value => (← value.getArr?).toList.mapM parseVlaBound
  return { declaration := (← getOptStr j "decl_id").map DeclarationId.mk
           ty := ← getStr j "type"
           sizeBytes := ← getNat j "size_bytes"
           alignmentBytes := ← getNat j "alignment_bytes"
           pointeeSizeBytes := ← getOptNat j "pointee_size_bytes"
           elementType := ← getOptStr j "element_type"
           elementSizeBytes := ← getOptNat j "element_size_bytes"
           boundDeclaration := (← getOptStr j "bound_decl_id").map DeclarationId.mk
           boundExpressionKind := (getOptNode j "bound_expr").bind (fun value =>
             match value.getObjVal? "kind" with
             | .ok (.str kind) => some kind
             | _ => none)
           boundExpression
           boundExpressions
           typeExpression := match getOptNode j "type_expr" with
             | none => none
             | some value => (parseVlaBound value).toOption
           typeofExpression := match getOptNode j "typeof_expr" with
             | none => none
             | some value => (parseVlaBound value).toOption
           unsupportedReason := ← getOptStr j "unsupported_reason" }

def parseStructuredExprType (j : Json) : Except String StructuredExprType := withCtx "structured_expr_type" do
  return { exprId := some (DeclarationId.mk (← getStr j "expr_id"))
           offset := ← getNat j "offset"
           endOffset := ← getOptNat j "end_offset"
           kind := (← getOptStr j "expr_kind").getD ""
           type := ← parseStructuredQualType (← getField j "type") }

def parseEnvelope (j : Json) : Except String Envelope := withCtx "envelope" do
  let ver ← getStr j "schema_version"
  unless ver == "c-0.1" do
    throw s!"unsupported schema_version {ver.quote} (this ingester reads 'c-0.1')"
  let tu ← getField j "translation_unit"
  -- The structured-type probe is part of the approved frontend boundary.
  -- An envelope that omits it cannot be interpreted soundly, even when no
  -- current consumer happens to need a structured fact.
  let structuredTypesJson ← getField j "structured_types"
  let frontendVersion ← getFrontendVersion j
  unless frontendVersion == pinnedFrontendVersion do
    throw s!"unsupported frontend.version {frontendVersion.quote} (this ingester pins {pinnedFrontendVersion.quote})"
  return { schemaVersion := ver
           language := ← getStr j "language"
           frontendVersion
           profileId := ← getStr j "profile_id"
           profileFlags := ← (← getArr j "profile_flags").mapM (·.getStr?)
           sourceFile := ← getStr j "source_file"
           sourceSha256 := ← getStr j "source_sha256"
           unit := { items := ← (← getArr tu "decls").mapM parseTopLevel }
           externals := ← (← getArr j "externals").mapM parseExternal
           definitionRegistry := ← match getOptNode j "definition_registry" with
             | none => pure []
             | some value => (← value.getArr?).toList.mapM parseDefinitionRegistryEntry
           zeroNullPointer := ← match j.getObjVal? "zero_null_pointer" with
             | .ok _ => getBool j "zero_null_pointer"
             | .error _ => pure false
           typeLayouts := ← match getOptNode j "type_layouts" with
             | none => pure []
             | some a => do
                 let xs ← a.getArr?
                 xs.toList.mapM parseTypeLayout
           structuredTypes := ← do
             let xs ← structuredTypesJson.getArr?
             xs.toList.mapM parseStructuredType
           structuredExprTypes := ← match getOptNode j "structured_expr_types" with
             | none => pure []
             | some a => do
                 let xs ← a.getArr?
                 xs.toList.mapM parseStructuredExprType
           recordKinds := ← match getOptNode j "record_kinds" with
             | none => pure []
             | some a => do
                 let xs ← a.getArr?
                 xs.toList.mapM (fun row => do
                   let id ← DeclarationId.mk <$> getStr row "decl_id"
                   let isUnion ← getBool row "is_union"
                   pure (id, isUnion)) }

def parseEnvelopeString (s : String) : Except String Envelope := do
  match Json.parse s with
  | .error e => .error s!"invalid JSON: {e}"
  | .ok j => parseEnvelope j

end LeanModels.C
