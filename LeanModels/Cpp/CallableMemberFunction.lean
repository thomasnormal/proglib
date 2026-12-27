import LeanModels.Cpp.ObjectBackedMemberBody

namespace LeanModels.Cpp

/-!
  Receiver-aware structural admission for the narrow instance-method body
  profile.  Ordinary `CallableFunction` admission remains the free/static
  function path.  An instance method keeps its declaration, method profile,
  defining body and receiver/field evidence together, so no implicit object is
  erased by passing it through the free-function record.
-/

structure CallableMemberFunction where
  declaration : LocalFunctionDeclaration
  profile : IntegralMemberMethodProfile
  body : IntegralObjectMethodBody
  deriving Repr, BEq, Inhabited

private def canonicalOf (probe : DeclarationProbe) (declaration : Declaration) :
    Except String FrontendHandle := do
  let rows := probe.declarations.filter (fun row => row.id.value == declaration.id)
  let row :: rest := rows | throw "callable member: missing method metadata"
  unless rest.all (·.raw == row.raw) do
    throw "callable member: conflicting method metadata"
  pure row.canonical

/- Admit only the source-shaped, direct object-body slice already covered by
   `IntegralObjectMethodBody`.  The separate record is the receiver-aware
   boundary.  It deliberately does not reinterpret an instance method as a
   free function. -/
def admitCallableMemberFunction (probe : DeclarationProbe) (path : List Nat) :
    Except String CallableMemberFunction := do
  let declaration ← admitLocalInstanceMethodDeclaration probe path
  let canonical ← canonicalOf probe declaration.occurrence
  let profile ← IntegralMemberMethodProfile.admit probe canonical
    |>.mapError (fun _ => "callable member: method profile refused")
  let body ← IntegralObjectMethodBody.admit probe canonical
    |>.mapError (fun _ => "callable member: receiver-aware body refused")
  pure {declaration, profile, body}

end LeanModels.Cpp
