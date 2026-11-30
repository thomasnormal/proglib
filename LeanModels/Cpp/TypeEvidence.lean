import LeanModels.Cpp.Evidence

namespace LeanModels.Cpp

abbrev CppTypeEvidence := LeanModels.Clang.QualType

namespace CppTypeEvidence

/- Compatibility names for literals emitted by the pre-QualType exporters.  The
   generated TinyXML-2 captures remain parser output and use these names while
   their provenance is refreshed. -/
abbrev builtin := LeanModels.Clang.QualType.builtin
abbrev qualified := LeanModels.Clang.QualType.qualified

def beq (left right : CppTypeEvidence) : Bool := LeanModels.Clang.QualType.beq left right

def beqList (left right : List CppTypeEvidence) : Bool :=
  LeanModels.Clang.QualType.beqList left right

end CppTypeEvidence

structure TypeEvidenceRow where
  ordinal : Nat
  occurrence : FrontendHandle
  canonical : FrontendHandle
  type : CppTypeEvidence
  deriving Repr, BEq, Inhabited

private def parseBuiltin (name : String) : Except String CppIntType :=
  match name with
  | "bool" => .ok .boolean
  | "char" => .ok .char
  | "signed char" => .ok .signedChar
  | "unsigned char" => .ok .unsignedChar
  | "short" | "short int" => .ok .short
  | "unsigned short" | "unsigned short int" => .ok .unsignedShort
  | "int" => .ok .int
  | "unsigned" | "unsigned int" => .ok .unsignedInt
  | "long" | "long int" => .ok .long
  | "unsigned long" | "unsigned long int" => .ok .unsignedLong
  | "long long" | "long long int" => .ok .longLong
  | "unsigned long long" | "unsigned long long int" => .ok .unsignedLongLong
  | _ => .error s!"unsupported builtin C++ type: {name}"

partial def parseCppTypeEvidence (raw : Raw) : Except String CppTypeEvidence := do
  let kind ← evidenceText raw "kind"
  match kind with
  | "builtin" =>
      let name ← evidenceText raw "name"
      if name == "void" then pure .void else pure (.builtin (← parseBuiltin name))
  | "pointer" => .ok (.pointer (← parseCppTypeEvidence (← evidenceField raw "pointee")))
  | "lvalue-reference" =>
      .ok (.lvalueReference (← parseCppTypeEvidence (← evidenceField raw "referent")))
  | "rvalue-reference" =>
      .ok (.rvalueReference (← parseCppTypeEvidence (← evidenceField raw "referent")))
  | "qualified" =>
      let isConst ← evidenceBool raw "const"
      let isVolatile ← evidenceBool raw "volatile"
      if !isConst && !isVolatile then .error "structured type qualifier is empty"
      else .ok (.qualified isConst isVolatile
        (← parseCppTypeEvidence (← evidenceField raw "base")))
  | "function" =>
      let parameters ← match ← evidenceField raw "parameters" with
        | .array values => values.mapM parseCppTypeEvidence
        | _ => .error "structured type parameters: expected array"
      .ok (.function (← parseCppTypeEvidence (← evidenceField raw "result"))
        parameters (← evidenceBool raw "variadic"))
  | "record" => .ok (.record (← evidenceHandle raw "declaration"))
  | "enumeration" =>
      let declaration ← evidenceHandle raw "declaration"
      match raw.field "underlying" with
      | none => .ok (.enumeration declaration)
      | some underlying =>
          let name ← evidenceText underlying "name"
          match LeanModels.Clang.CBuiltin.ofName name with
          | some kind => .ok (.enumerationWithUnderlying declaration kind)
          | none => .error s!"unsupported enumeration underlying type: {name}"
  | _ => .error s!"unsupported structured C++ type kind: {kind}"

private def CppTypeEvidence.referencedHandles : CppTypeEvidence → List FrontendHandle
  | .void | .builtin _ | .cBuiltin _ | .cBuiltinKind _ | .builtinFunction => []
  | .array element _ => CppTypeEvidence.referencedHandles element
  | .pointer pointee | .lvalueReference pointee | .rvalueReference pointee =>
      CppTypeEvidence.referencedHandles pointee
  | .qualified _ _ base | .restrictQualified base => CppTypeEvidence.referencedHandles base
  | .function result parameters _ =>
      CppTypeEvidence.referencedHandles result ++
        parameters.flatMap CppTypeEvidence.referencedHandles
  | .record declaration | .enumeration declaration
  | .enumerationWithUnderlying declaration _ => [declaration]
  | .typedefRef declaration => [declaration]

private def CppTypeEvidence.containsUnsupportedReference (type : CppTypeEvidence)
    (declarations : List DeclarationEvidenceRow) : Bool :=
  type.referencedHandles.any fun handle =>
    !declarations.any fun declaration => declaration.id == handle

/-- Every record/enum reference in a projected type has declaration metadata. -/
def CppTypeEvidence.referencesKnown (type : CppTypeEvidence)
    (declarations : List DeclarationEvidenceRow) : Bool :=
  !type.containsUnsupportedReference declarations

private def parseTypeEvidenceRow (ordinal : Nat) (raw : Raw) : Except String TypeEvidenceRow := do
  requireEvidenceText raw "type_api" "Clang::QualType structured type projection v1"
  return {
    ordinal
    occurrence := ← evidenceHandle raw "occurrence"
    canonical := ← evidenceHandle raw "canonical"
    type := ← parseCppTypeEvidence (← evidenceField raw "type")
  }

private def sameTypeEvidence (left right : TypeEvidenceRow) : Bool :=
  left.occurrence == right.occurrence && left.canonical == right.canonical &&
    left.type == right.type

def parseTypeEvidenceRows (raw : Raw) : Except String (List TypeEvidenceRow) := do
  let values ← match raw with
    | .array values => .ok values
    | _ => .error "type evidence: expected array"
  values.zipIdx.mapM fun (value, ordinal) => parseTypeEvidenceRow ordinal value

def validateTypeEvidence (probe : DeclarationProbe) (rows : List TypeEvidenceRow) :
    Except String Unit := do
  let rec validate (remaining : List TypeEvidenceRow) (seen : List TypeEvidenceRow) :
      Except String Unit := do
    match remaining with
    | [] => return
    | row :: rest =>
        let occurrences := probe.declarations.filter (fun declaration => declaration.id == row.occurrence)
        if occurrences.isEmpty then
          throw "structured type evidence occurrence is absent from declaration metadata"
        if occurrences.any (fun declaration => declaration.canonical != row.canonical) then
          throw "structured type evidence canonical handle disagrees with declaration metadata"
        if row.type.containsUnsupportedReference probe.declarations then
          throw "structured type evidence references an absent declaration"
        if seen.any (fun prior => prior.occurrence == row.occurrence && !sameTypeEvidence prior row) then
          throw "conflicting structured type evidence for declaration occurrence"
        validate rest (row :: seen)
  validate rows []

def parseValidatedTypeEvidence (probe : DeclarationProbe) :
    Except String (List TypeEvidenceRow) := do
  requireEvidenceText probe.metadata "type_evidence_api"
    "Clang::QualType structured type projection v1"
  let rows ← parseTypeEvidenceRows (← evidenceField probe.metadata "type_evidence")
  validateTypeEvidence probe rows
  return rows

def typeEvidenceFor (rows : List TypeEvidenceRow) (occurrence : FrontendHandle) :
    Option CppTypeEvidence :=
  rows.find? (fun row => row.occurrence == occurrence) |>.map (·.type)

end LeanModels.Cpp
