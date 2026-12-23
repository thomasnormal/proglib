import LeanModels.Cpp.ObjectBackedMemberBody

namespace LeanModels.Cpp.ObjectBackedMemberBodyTests

private def h (value : String) : FrontendHandle := ⟨value⟩
private def intType : CppTypeEvidence := .builtin .int
private def value (n : Int) : IntegralValue := ⟨.signed 32, n⟩
private def schema : IntegralRecordSchema := {
  declaration := h "Box", name := "Box", fields := [
    {declaration := h "left", name := "left", type := intType, isMutable := false},
    {declaration := h "cache", name := "cache", type := intType, isMutable := true}]}

private def profile (constant : Bool) : IntegralMemberMethodProfile := {
  method := h "readOrWrite", resultType := intType, parameters := [intType],
  isConst := constant, isStatic := false, bodyKind := "CompoundStmt"}

private def body : IntegralMemberMethodBody := {
  canonical := h "readOrWrite", definition := h "readOrWrite", bodyKind := "CompoundStmt"}

private def field : IntegralMemberThisFieldAccess := {
  method := h "readOrWrite", definition := h "readOrWrite", owner := h "Box",
  field := h "cache", name := "cache", receiverType := "Box *", fieldType := "int",
  methodName := "readOrWrite"}

private def readRule : IntegralObjectMethodBody := {
  profile := {profile false with resultType := intType, parameters := []},
  body, field, fieldType := intType, operation := .read}

private def requiredArgumentReadRule : IntegralObjectMethodBody := {
  profile := profile false, body, field, fieldType := intType, operation := .read}

private def writeRule : IntegralObjectMethodBody := {
  profile := profile false, body, field, fieldType := intType,
  operation := .write (h "amount") intType}

private def constReadRule : IntegralObjectMethodBody := {readRule with profile := profile true}

private def setup : Except IntegralRecordError (IntegralRecordStore × IntegralRecordRef) := do
  let empty ← IntegralRecordStore.empty .lp64
  empty.create schema .automatic [value 4, value 9]

private def malformedProbe : DeclarationProbe := {
  ast := .object [
    ("kind", .string "TranslationUnitDecl"),
    ("inner", .array [
      .object [
        ("kind", .string "CXXMethodDecl"),
        ("id", .string "readOrWrite"),
        ("inner", .array [])]])],
  metadata := .object [], declarations := []}

private def invocationRows : Except IntegralRecordError
    (Bool × Bool × Bool × Bool × Bool × Bool) := do
  let (store, receiver) ← setup
  let readValue ← match readRule.invoke store receiver with
    | .ok (_, some got) => pure (got == value 9)
    | _ => throw .incoherentStore
  let updated ← match writeRule.invoke store receiver (some intType) (some (value 17)) with
    | .ok (next, none) => pure next
    | _ => throw .incoherentStore
  let written ← updated.readMember receiver (h "cache")
  let ended ← store.endLifetime receiver
  let dead := readRule.invoke ended receiver
  let constant ← store.borrow receiver.object true
  let constDenied := writeRule.invoke store constant (some intType) (some (value 18))
  let ownerDenied := readRule.invoke store {receiver with declaration := h "Other"}
  let requiredArgumentDenied := requiredArgumentReadRule.invoke store receiver
  pure (readValue, written == value 17,
    dead matches .error (.receiverLifetime .lifetimeEnded),
    constDenied matches .error .constReceiver,
    ownerDenied matches .error .receiverOwnerMismatch,
    requiredArgumentDenied matches .error .parameterMismatch)

private def transitionRows : Except IntegralRecordError Bool := do
  let empty ← IntegralRecordStore.empty .lp64
  let (store, receiver) ← empty.create schema .dynamic [value 4, value 9]
  let access ← store.memberRef receiver (h "cache")
  let ended ← store.endLifetime receiver
  let released ← ended.releaseStorage receiver
  pure (released.memory.read access matches .error (.lifetime .storageReleased))

#guard invocationRows.toOption == some (true, true, true, true, true, true)
#guard transitionRows.toOption == some true
#guard IntegralObjectMethodBody.admit malformedProbe (h "readOrWrite") matches .error _

private theorem kernelRows :
    (invocationRows.toOption == some (true, true, true, true, true, true) &&
      transitionRows.toOption == some true) = true := by
  decide

#print axioms kernelRows

end LeanModels.Cpp.ObjectBackedMemberBodyTests
