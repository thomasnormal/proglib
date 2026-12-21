import LeanModels.Cpp.MemberCalls

namespace LeanModels.Cpp

/-!
  Nested member-call receiver semantics.  This is deliberately a small AST
  bridge.  The parser's two `CXXMemberCallExpr` nodes remain the source of
  identity, names, types, value categories and conversion wrappers.  The
  caller supplies the object produced by the inner call and its object-store
  state.  No object, pointer value, layout or lifetime is inferred from a
  spelling.

  The cases correspond to N4950 [expr.call] (the postfix expression is the
  selected member-call receiver), [class.mfct.non.static] (a non-static member
  call has an object expression), [class.temporary] (a temporary is destroyed
  at the end of its full-expression unless its lifetime is extended), and
  [basic.life] (an object outside its lifetime cannot be used as a receiver).

  Admission checks the referenced declaration kind before the member type.  A
  node that lacks both a `CXXMethodDecl` kind and a non-empty `qualType`
  therefore refuses as `unsupportedReceiver`; `malformedType` applies after a
  valid method declaration kind has been established.
-/

structure NestedMemberCallSyntax where
  innerMethod : FrontendHandle
  outerMethod : FrontendHandle
  innerName : String
  outerName : String
  innerReceiverType : String
  innerResultType : String
  outerReceiverType : String
  outerResultType : String
  innerValueCategory : String
  outerValueCategory : String
  innerReceiverIsArrow : Bool
  outerReceiverIsArrow : Bool
  innerReceiverCasts : List String := []
  outerReceiverCasts : List String := []
  deriving Repr, BEq, Inhabited

inductive NestedMemberCallSyntaxError where
  | notMemberCall
  | malformedChildren
  | unsupportedArguments
  | unsupportedReceiver
  | missingMethodHandle
  | malformedName
  | malformedType
  | malformedValueCategory
  deriving Repr, BEq, Inhabited

namespace NestedMemberCallSyntax

private def children (raw : Raw) : Except NestedMemberCallSyntaxError (List Raw) :=
  match raw.field "inner" with
  | some (.array values) => .ok values
  | _ => .error .malformedChildren

private def oneChild (raw : Raw) : Except NestedMemberCallSyntaxError Raw :=
  do
    match ← children raw with
    | [child] => pure child
    | _ => throw .malformedChildren

private def nonemptyField (raw : Raw) (field : String) : Except NestedMemberCallSyntaxError String :=
  match raw.field field with
  | some value =>
      match value.text "qualType" with
      | some spelling => if spelling.isEmpty then .error .malformedType else .ok spelling
      | none => .error .malformedType
  | none => .error .malformedType

private def nonemptyText (raw : Raw) (field : String) : Except NestedMemberCallSyntaxError String :=
  match raw.text field with
  | some spelling => if spelling.isEmpty then .error .malformedValueCategory else .ok spelling
  | none => .error .malformedValueCategory

private def nameField (raw : Raw) : Except NestedMemberCallSyntaxError String :=
  match raw.text "name" with
  | some value => if cppIdentifier value then .ok value else .error .malformedName
  | none => .error .malformedName

private def methodHandle (raw : Raw) : Except NestedMemberCallSyntaxError FrontendHandle :=
  match raw.field "referencedMemberDecl" with
  | some (.string value) => (parseFrontendHandle value).mapError (fun _ => .missingMethodHandle)
  | some value => do
      unless value.text "kind" == some "CXXMethodDecl" do throw .unsupportedReceiver
      (evidenceHandle value "id").mapError (fun _ => .missingMethodHandle)
  | none => .error .missingMethodHandle

mutual
  /-- A structural bound for the parser-node walk below.  The bound is derived
  from the node itself, so admission never relies on an arbitrary fuel
  constant. -/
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

private def receiverCasts (fuel : Nat) (raw : Raw) : Except NestedMemberCallSyntaxError (Raw × List String) :=
  match fuel with
  | 0 => .error .unsupportedReceiver
  | fuel + 1 =>
      match raw.text "kind" with
      | some "CXXMemberCallExpr" => .ok (raw, [])
      | some "ImplicitCastExpr" => do
          let cast ← match raw.text "castKind" with
            | some value => pure value
            | none => throw .unsupportedReceiver
          unless cast == "LValueToRValue" || cast == "NoOp" || cast == "UncheckedDerivedToBase" do
            throw .unsupportedReceiver
          let child ← oneChild raw
          let (call, rest) ← receiverCasts fuel child
          pure (call, cast :: rest)
      | some "DeclRefExpr" => .ok (raw, [])
      | _ => throw .unsupportedReceiver

private structure CallPart where
  method : FrontendHandle
  name : String
  receiverType : String
  resultType : String
  valueCategory : String
  receiver : Raw
  casts : List String
  receiverIsArrow : Bool

private def callPart (raw : Raw) : Except NestedMemberCallSyntaxError CallPart := do
  unless raw.text "kind" == some "CXXMemberCallExpr" do throw .notMemberCall
  let callChildren ← children raw
  let member ← match callChildren with
    | [member] => pure member
    | [] => throw .malformedChildren
    | _ => throw .unsupportedArguments
  unless member.text "kind" == some "MemberExpr" do throw .unsupportedReceiver
  let receiverIsArrow ← match member.field "isArrow" with
    | some (.bool value) => pure value
    | _ => throw .unsupportedReceiver
  let method ← methodHandle member
  let name ← nameField member
  let receiverType ← nonemptyField member "type"
  let valueCategory ← nonemptyText member "valueCategory"
  let receiver ← oneChild member
  let (base, casts) ← receiverCasts (rawSize receiver) receiver
  let resultType ← nonemptyField raw "type"
  let receiver := base
  pure {method, name, receiverType, resultType, valueCategory, receiver, casts, receiverIsArrow}

/-- Admit exactly an outer member call whose receiver expression is an inner
member call.  Both calls must have zero arguments.  Conversion wrappers are
retained in source order.  The returned object is not manufactured here.
-/
def admit (raw : Raw) : Except NestedMemberCallSyntaxError NestedMemberCallSyntax := do
  let outer ← callPart raw
  let innerRaw ← match outer.receiver.text "kind" with
    | some "CXXMemberCallExpr" => pure outer.receiver
    | _ => throw .unsupportedReceiver
  let inner ← callPart innerRaw
  pure {
    innerMethod := inner.method, outerMethod := outer.method,
    innerName := inner.name, outerName := outer.name,
    innerReceiverType := inner.receiverType, innerResultType := inner.resultType,
    outerReceiverType := outer.receiverType, outerResultType := outer.resultType,
    innerValueCategory := inner.valueCategory, outerValueCategory := outer.valueCategory,
    innerReceiverIsArrow := inner.receiverIsArrow, outerReceiverIsArrow := outer.receiverIsArrow,
    innerReceiverCasts := inner.casts, outerReceiverCasts := outer.casts}

end NestedMemberCallSyntax

inductive NestedMemberCallError where
  | syntax (reason : NestedMemberCallSyntaxError)
  | missingObject (object : ObjectId)
  | receiverTypeMismatch
  | resultTypeMismatch
  | receiverOutsideLifetime (reason : ObjectError)
  | receiverNotInitialized
  | nonConstMethodOnConstReceiver
  deriving Repr, BEq, Inhabited

structure NestedMemberCallBinding where
  evidence : NestedMemberCallSyntax
  resultObject : ObjectId
  receiverType : CppTypeEvidence
  methodConst : Bool
  deriving Repr, BEq, Inhabited

namespace NestedMemberCall

private def typeSpelling : CppTypeEvidence → String
  | .void => "void"
  | .builtin kind =>
      match kind with
      | .boolean => "bool"
      | .char => "char"
      | .signedChar => "signed char"
      | .unsignedChar => "unsigned char"
      | .short => "short"
      | .unsignedShort => "unsigned short"
      | .int => "int"
      | .unsignedInt => "unsigned int"
      | .long => "long"
      | .unsignedLong => "unsigned long"
      | .longLong => "long long"
      | .unsignedLongLong => "unsigned long long"
  | .pointer base => typeSpelling base ++ " *"
  | .lvalueReference base => typeSpelling base ++ " &"
  | .rvalueReference base => typeSpelling base ++ " &&"
  | .qualified isConst isVolatile base =>
      (if isConst then "const " else "") ++ (if isVolatile then "volatile " else "") ++
        typeSpelling base
  | .record declaration => declaration.value
  | .enumeration declaration => declaration.value
  | .enumerationWithUnderlying declaration _ => declaration.value
  | .typedefRef declaration => declaration.value
  | .array base _ => typeSpelling base ++ " []"
  | .function result _ _ => typeSpelling result ++ " ()"
  | .cBuiltin name => name
  | .cBuiltinKind kind =>
      match kind with
      | .bool => "bool"
      | .char => "char"
      | .signedChar => "signed char"
      | .unsignedChar => "unsigned char"
      | .short => "short"
      | .unsignedShort => "unsigned short"
      | .int => "int"
      | .unsignedInt => "unsigned int"
      | .long => "long"
      | .unsignedLong => "unsigned long"
      | .longLong => "long long"
      | .unsignedLongLong => "unsigned long long"
      | .float => "float"
      | .double => "double"
      | .longDouble => "long double"
      | .wchar => "wchar_t"
      | .int128 => "__int128"
      | .uint128 => "unsigned __int128"
  | .builtinFunction => "builtin-function"
  | .restrictQualified base => typeSpelling base

private def isPointer : CppTypeEvidence → Bool
  | .pointer _ => true
  | .qualified _ _ base => isPointer base
  | .restrictQualified base => isPointer base
  | _ => false

private def constQualified : CppTypeEvidence → Bool
  | .qualified true _ _ => true
  | .qualified _ _ base => constQualified base
  | _ => false

private def liveType (store : ObjectStore) (object : ObjectId) :
    Except NestedMemberCallError CppTypeEvidence :=
  match store.readType object with
  | .ok type => .ok type
  | .error (.missing _) => .error (.missingObject object)
  | .error .notInitialized => .error .receiverNotInitialized
  | .error reason => .error (.receiverOutsideLifetime reason)

/-- Bind the outer call to the object identity returned by the inner call.
The identity is an explicit state fact.  [expr.call] and
[class.mfct.non.static] do not permit selecting a different receiver from the
inner result's type spelling.
-/
def bind (evidence : NestedMemberCallSyntax) (store : ObjectStore) (resultObject : ObjectId)
    (receiverType : CppTypeEvidence) (methodConst : Bool) :
    Except NestedMemberCallError NestedMemberCallBinding := do
  unless !evidence.innerResultType.isEmpty && !evidence.outerReceiverType.isEmpty do
    throw .resultTypeMismatch
  unless evidence.innerResultType == evidence.outerReceiverType do
    throw .resultTypeMismatch
  unless evidence.outerReceiverType == typeSpelling receiverType do
    throw .receiverTypeMismatch
  unless isPointer receiverType == evidence.outerReceiverIsArrow do
    throw .receiverTypeMismatch
  let actual ← liveType store resultObject
  unless actual == receiverType do throw .receiverTypeMismatch
  unless methodConst || !constQualified actual do throw .nonConstMethodOnConstReceiver
  pure {evidence, resultObject, receiverType, methodConst}

/-- Sequence the inner result materialization before the outer member call.
The returned object id is exactly the bound inner result id.  An ended,
released or uninitialized receiver is an explicit refusal under [basic.life].
-/
def call (binding : NestedMemberCallBinding) (store : ObjectStore) :
    Except NestedMemberCallError (ObjectStore × ObjectId) := do
  let _ ← liveType store binding.resultObject
  pure (store, binding.resultObject)

def endTemporaryReceiver (binding : NestedMemberCallBinding) (store : ObjectStore) :
    Except NestedMemberCallError ObjectStore :=
  store.endFullExpression [binding.resultObject] |>.mapError fun reason =>
    .receiverOutsideLifetime reason

def extendReferenceReceiver (binding : NestedMemberCallBinding) (store : ObjectStore) :
    Except NestedMemberCallError ObjectStore :=
  store.extendTemporary binding.resultObject |>.mapError fun reason =>
    .receiverOutsideLifetime reason

def endExtendedReceiver (binding : NestedMemberCallBinding) (store : ObjectStore) :
    Except NestedMemberCallError ObjectStore :=
  store.endScope [binding.resultObject] |>.mapError fun reason =>
    .receiverOutsideLifetime reason

end NestedMemberCall

end LeanModels.Cpp
