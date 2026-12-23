import LeanModels.Cpp.MemberGetters
import LeanModels.Cpp.MemberCalls
import LeanModels.Cpp.RecordObjects

namespace LeanModels.Cpp

/-!
  Object-backed non-static member bodies.  This slice keeps the parser nodes
  as the source of the operation.  It admits only a one-statement body whose
  operation is a direct `this->field` return or assignment from one parameter.
  The receiver and field are joined to an explicit `IntegralRecordStore` at
  invocation time.  [class.mfct.non.static] and [class.this] supply the object
  identity, [expr.call] supplies parameter-before-body sequencing,
  [class.mem.general] supplies member-subobject identity, and [basic.life]
  supplies the lifetime refusals.  Temporary destruction and reference
  extension remain explicit store transitions.
-/

inductive IntegralObjectMethodOperation where
  | read
  | write (parameter : FrontendHandle) (parameterType : CppTypeEvidence)
  deriving Repr, BEq, Inhabited

structure IntegralObjectMethodBody where
  profile : IntegralMemberMethodProfile
  body : IntegralMemberMethodBody
  field : IntegralMemberThisFieldAccess
  fieldType : CppTypeEvidence
  operation : IntegralObjectMethodOperation
  deriving Repr, BEq, Inhabited

inductive IntegralObjectMethodBodyError where
  | missingMethodNode
  | malformedChildren
  | unsupportedBodyEvent
  | malformedFieldAccess
  | fieldMismatch
  | parameterMismatch
  | missingFieldEvidence
  | receiverOwnerMismatch
  | constReceiver
  | receiverLifetime (reason : ObjectError)
  | object (reason : IntegralRecordError)
  | integral (reason : IntegralObjectError)
  deriving Repr, BEq, Inhabited

namespace IntegralObjectMethodBody

mutual
  private def rawSize : Raw → Nat
    | .null => 1
    | .bool _ => 1
    | .number _ => 1
    | .string _ => 1
    | .array values => 1 + rawSizeList values
    | .object fields => 1 + rawSizeFields fields

  private def rawSizeList : List Raw → Nat
    | [] => 0
    | value :: rest => rawSize value + rawSizeList rest

  private def rawSizeFields : List (String × Raw) → Nat
    | [] => 0
    | (_, value) :: rest => rawSize value + rawSizeFields rest
end

private def nodesById : Nat → String → Raw → List Raw
  | 0, _, _ => []
  | _fuel + 1, _, .null => []
  | _fuel + 1, _, .bool _ => []
  | _fuel + 1, _, .number _ => []
  | _fuel + 1, _, .string _ => []
  | fuel + 1, wanted, .array values =>
      values.flatMap (nodesById fuel wanted)
  | fuel + 1, wanted, node@(.object fields) =>
      (if node.text "id" == some wanted then [node] else []) ++
        fields.flatMap (fun (_, value) => nodesById fuel wanted value)

private def children (raw : Raw) : Except IntegralObjectMethodBodyError (List Raw) :=
  match raw.field "inner" with
  | some (.array values) => .ok values
  | _ => .error .malformedChildren

private def oneChild (raw : Raw) : Except IntegralObjectMethodBodyError Raw := do
  match ← children raw with
  | [child] => pure child
  | _ => throw .malformedChildren

private def handleField (raw : Raw) (name : String) :
    Except IntegralObjectMethodBodyError FrontendHandle :=
  match raw.field name with
  | some (.string value) =>
      (parseFrontendHandle value).mapError (fun _ => .malformedFieldAccess)
  | some value => (evidenceHandle value "id").mapError (fun _ => .malformedFieldAccess)
  | none => throw .malformedFieldAccess

private def definingMethodRaw (probe : DeclarationProbe) (definition : FrontendHandle) :
    Except IntegralObjectMethodBodyError Raw := do
  let nodes := (nodesById (rawSize probe.ast) definition.value probe.ast).filter
    (·.text "kind" == some "CXXMethodDecl")
  let node :: rest := nodes | throw .missingMethodNode
  unless rest.all (· == node) do throw .missingMethodNode
  pure node

private def compoundBody (method : Raw) : Except IntegralObjectMethodBodyError Raw := do
  let bodies := (← children method).filter (·.text "kind" == some "CompoundStmt")
  match bodies with
  | [body] => pure body
  | _ => throw .unsupportedBodyEvent

private def directThisField (raw : Raw) :
    Except IntegralObjectMethodBodyError FrontendHandle := do
  unless raw.text "kind" == some "MemberExpr" &&
      raw.field "isArrow" == some (.bool true) &&
      raw.text "valueCategory" == some "lvalue" do
    throw .malformedFieldAccess
  let base ← oneChild raw
  unless base.text "kind" == some "CXXThisExpr" && (← children base).isEmpty do
    throw .malformedFieldAccess
  handleField raw "referencedMemberDecl"

private def loadValue (raw : Raw) : Except IntegralObjectMethodBodyError Raw :=
  match raw.text "kind", raw.text "castKind" with
  | some "ImplicitCastExpr", some "LValueToRValue" => oneChild raw
  | some "MemberExpr", _ => pure raw
  | _, _ => throw .unsupportedBodyEvent

private def parameterDecl (raw : Raw) :
    Except IntegralObjectMethodBodyError FrontendHandle := do
  unless raw.text "kind" == some "DeclRefExpr" do throw .unsupportedBodyEvent
  handleField raw "referencedDecl"

private def parameterEvidence (method : Raw) (profile : IntegralMemberMethodProfile)
    (parameter : FrontendHandle) : Except IntegralObjectMethodBodyError CppTypeEvidence := do
  let parameters := (← children method).filter (·.text "kind" == some "ParmVarDecl")
  let some (parameterRaw, index) := parameters.zipIdx.find?
      (fun (raw, _) => raw.field "id" == some (.string parameter.value))
    | throw .parameterMismatch
  let some parameterType := profile.parameters[index]? | throw .parameterMismatch
  unless parameters.length == profile.parameters.length do throw .parameterMismatch
  unless parameterRaw.text "id" == some parameter.value do throw .parameterMismatch
  pure parameterType

private def bodyOperation (method : Raw) (body : Raw) (profile : IntegralMemberMethodProfile)
    (field : IntegralMemberThisFieldAccess) :
    Except IntegralObjectMethodBodyError IntegralObjectMethodOperation := do
  match ← children body with
  | [statement] =>
      match statement.text "kind" with
      | some "ReturnStmt" =>
          let returned ← loadValue (← oneChild statement)
          let selected ← directThisField returned
          unless selected == field.field do throw .fieldMismatch
          pure .read
      | some "BinaryOperator" =>
          unless statement.text "opcode" == some "=" do throw .unsupportedBodyEvent
          let [left, right] ← children statement | throw .malformedChildren
          let selected ← directThisField left
          unless selected == field.field do throw .fieldMismatch
          let parameter ← parameterDecl (← loadValue right)
          let parameterType ← parameterEvidence method profile parameter
          pure (.write parameter parameterType)
      | _ => throw .unsupportedBodyEvent
  | _ => throw .unsupportedBodyEvent

private def fieldTypeEvidence (probe : DeclarationProbe) (field : FrontendHandle) :
    Except IntegralObjectMethodBodyError CppTypeEvidence := do
  let rows ← parseValidatedTypeEvidence probe |>.mapError (fun _ => .missingFieldEvidence)
  match typeEvidenceFor rows field with
  | some type => pure type
  | none => throw .missingFieldEvidence

def admit (probe : DeclarationProbe) (method : FrontendHandle) :
    Except IntegralObjectMethodBodyError IntegralObjectMethodBody := do
  let profile ← IntegralMemberMethodProfile.admit probe method
    |>.mapError (fun _ => .unsupportedBodyEvent)
  let body ← IntegralMemberMethodBody.admit probe method
    |>.mapError (fun _ => .unsupportedBodyEvent)
  let field ← IntegralMemberThisFieldAccess.admit probe body
    |>.mapError (fun _ => .malformedFieldAccess)
  let methodRaw ← definingMethodRaw probe body.definition
  let bodyRaw ← compoundBody methodRaw
  let selectedType ← fieldTypeEvidence probe field.field
  let operation ← bodyOperation methodRaw bodyRaw profile field
  match operation with
  | .read =>
      unless profile.parameters.isEmpty do throw .parameterMismatch
      unless profile.resultType == selectedType do throw .fieldMismatch
  | .write _ parameterType =>
      unless profile.parameters.length == 1 do throw .parameterMismatch
      unless parameterType == selectedType do throw .parameterMismatch
  pure {profile, body, field, fieldType := selectedType, operation}

private def mapRecordError : IntegralRecordError → IntegralObjectMethodBodyError
  | .integral (.lifetime reason) => .receiverLifetime reason
  | .integral reason => .integral reason
  | .object reason => .receiverLifetime reason
  | reason => .object reason

private def member (rule : IntegralObjectMethodBody) (receiver : IntegralRecordRef)
    (store : IntegralRecordStore) : Except IntegralObjectMethodBodyError IntegralObjectRef := do
  unless receiver.declaration == rule.field.owner do throw .receiverOwnerMismatch
  if receiver.readOnly && !rule.profile.isConst then throw .constReceiver
  store.memberRef receiver rule.field.field |>.mapError mapRecordError

def invoke (rule : IntegralObjectMethodBody) (store : IntegralRecordStore)
    (receiver : IntegralRecordRef) (argumentType : Option CppTypeEvidence := none)
    (argument : Option IntegralValue := none) :
    Except IntegralObjectMethodBodyError (IntegralRecordStore × Option IntegralValue) := do
  let access ← member rule receiver store
  match rule.operation with
  | .read =>
      unless rule.profile.parameters.isEmpty do throw .parameterMismatch
      unless argumentType.isNone && argument.isNone do throw .unsupportedBodyEvent
      let value ← store.memory.read access |>.mapError (fun reason => mapRecordError (.integral reason))
      pure (store, some value)
  | .write _ parameterType =>
      unless rule.profile.parameters.length == 1 do throw .parameterMismatch
      let some sourceType := argumentType | throw .parameterMismatch
      let some value := argument | throw .parameterMismatch
      unless sourceType == parameterType do throw .parameterMismatch
      let memory ← store.memory.assignConverted access sourceType value
        |>.mapError (fun reason => mapRecordError (.integral reason))
      let updated ← store.acceptMemory memory |>.mapError mapRecordError
      pure (updated, none)

end IntegralObjectMethodBody

end LeanModels.Cpp
