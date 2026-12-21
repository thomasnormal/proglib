import LeanModels.Cpp.NestedMemberCalls

namespace LeanModels.Cpp.NestedMemberCallTests

private def h (value : String) : FrontendHandle := ⟨value⟩
private def rawText (value : String) : Raw := .string value
private def rawObject (fields : List (String × Raw)) : Raw := .object fields

private def rawRef (id type : String) : Raw := rawObject [
  ("kind", rawText "DeclRefExpr"),
  ("type", rawObject [("qualType", rawText type)]),
  ("referencedDecl", rawObject [("id", rawText id)])]

private def rawMember (method _receiver name receiverType : String) (base : Raw) : Raw := rawObject [
  ("kind", rawText "MemberExpr"), ("isArrow", .bool true),
  ("valueCategory", rawText "prvalue"), ("name", rawText name),
  ("type", rawObject [("qualType", rawText receiverType)]),
  ("referencedMemberDecl", rawObject [("kind", rawText "CXXMethodDecl"),
    ("id", rawText method)]), ("inner", .array [base])]

private def rawMemberDirect (method name receiverType : String) (base : Raw) : Raw := rawObject [
  ("kind", rawText "MemberExpr"), ("isArrow", .bool false),
  ("valueCategory", rawText "prvalue"), ("name", rawText name),
  ("type", rawObject [("qualType", rawText receiverType)]),
  ("referencedMemberDecl", rawObject [("kind", rawText "CXXMethodDecl"),
    ("id", rawText method)]), ("inner", .array [base])]

private def rawMemberWithDeclKind (declKind method name receiverType : String) (base : Raw) : Raw :=
  rawObject [
    ("kind", rawText "MemberExpr"), ("isArrow", .bool true),
    ("valueCategory", rawText "prvalue"), ("name", rawText name),
    ("type", rawObject [("qualType", rawText receiverType)]),
    ("referencedMemberDecl", rawObject [("kind", rawText declKind),
      ("id", rawText method)]), ("inner", .array [base])]

private def rawCall (method receiver name receiverType resultType : String) (base : Raw) : Raw := rawObject [
  ("kind", rawText "CXXMemberCallExpr"),
  ("type", rawObject [("qualType", rawText resultType)]),
  ("inner", .array [rawMember method receiver name receiverType base])]

private def rawCallWithMember (member : Raw) (resultType : String) : Raw := rawObject [
  ("kind", rawText "CXXMemberCallExpr"),
  ("type", rawObject [("qualType", rawText resultType)]),
  ("inner", .array [member])]

private def rawCallWithArguments (method receiver name receiverType resultType : String)
    (base argument : Raw) : Raw := rawObject [
  ("kind", rawText "CXXMemberCallExpr"),
  ("type", rawObject [("qualType", rawText resultType)]),
  ("inner", .array [rawMember method receiver name receiverType base, argument])]

private def rawMemberMissingMethod (name receiverType : String) (base : Raw) : Raw := rawObject [
  ("kind", rawText "MemberExpr"), ("isArrow", .bool true),
  ("valueCategory", rawText "prvalue"), ("name", rawText name),
  ("type", rawObject [("qualType", rawText receiverType)]),
  ("inner", .array [base])]

private def nestedRaw : Raw :=
  rawCall "0x2" "0x1" "outer" "Inner *" "int"
    (rawCall "0x3" "0x1" "inner" "Source *" "Inner *"
      (rawRef "0x1" "Source *"))

private def nestedSyntax : Option NestedMemberCallSyntax :=
  (NestedMemberCallSyntax.admit nestedRaw).toOption

#guard nestedSyntax.map (fun call =>
  (call.innerMethod, call.outerMethod, call.innerName, call.outerName,
    call.innerResultType, call.outerReceiverType, call.outerResultType)) ==
  some (h "0x3", h "0x2", "inner", "outer", "Inner *", "Inner *", "int")

#guard NestedMemberCallSyntax.admit (rawCall "0x2" "0x1" "outer" "Outer *" "int"
    (rawRef "0x1" "Outer *")) matches .error .unsupportedReceiver

private def nestedInner : Raw :=
  rawCall "0x3" "0x1" "inner" "Source *" "Inner *"
    (rawRef "0x1" "Source *")

private def directNestedRaw : Raw := rawObject [
  ("kind", rawText "CXXMemberCallExpr"),
  ("type", rawObject [("qualType", rawText "int")]),
  ("inner", .array [rawMemberDirect "0x4" "outer" "Inner"
    (rawObject [
      ("kind", rawText "CXXMemberCallExpr"),
      ("type", rawObject [("qualType", rawText "Inner")]),
      ("inner", .array [rawMemberDirect "0x5" "inner" "Source"
        (rawRef "0x1" "Source")])])])]

#guard NestedMemberCallSyntax.admit directNestedRaw |>.isOk

#guard NestedMemberCallSyntax.admit (rawObject [
    ("kind", rawText "CXXMemberCallExpr"),
    ("type", rawObject [("qualType", rawText "int")]),
    ("inner", .array [])]) matches .error .malformedChildren
#guard NestedMemberCallSyntax.admit
    (rawCallWithMember (rawMemberMissingMethod "outer" "Outer *" nestedInner) "int")
    matches .error .missingMethodHandle
#guard NestedMemberCallSyntax.admit
    (rawCallWithMember (rawMember "0x2" "0x1" "bad-name" "Outer *" nestedInner) "int")
    matches .error .malformedName
#guard NestedMemberCallSyntax.admit
    (rawCallWithMember (rawObject [
      ("kind", rawText "MemberExpr"), ("isArrow", .bool true), ("name", rawText "outer"),
      ("valueCategory", rawText "prvalue"),
      ("type", rawObject [("qualType", rawText "")]),
      ("referencedMemberDecl", rawObject [("kind", rawText "CXXMethodDecl"),
        ("id", rawText "0x2")]),
      ("inner", .array [nestedInner])]) "int") matches .error .malformedType
#guard NestedMemberCallSyntax.admit
    (rawCallWithMember (rawObject [
      ("kind", rawText "MemberExpr"), ("isArrow", .bool true), ("name", rawText "outer"),
      ("valueCategory", rawText "prvalue"),
      ("type", rawObject [("qualType", rawText "")]),
      ("referencedMemberDecl", rawObject [("id", rawText "0x2")]),
      ("inner", .array [nestedInner])]) "int") matches .error .unsupportedReceiver
#guard NestedMemberCallSyntax.admit
    (rawCallWithMember (rawObject [
      ("kind", rawText "MemberExpr"), ("isArrow", .bool true), ("name", rawText "outer"),
      ("valueCategory", rawText ""),
      ("type", rawObject [("qualType", rawText "Outer *")]),
      ("referencedMemberDecl", rawObject [("kind", rawText "CXXMethodDecl"),
        ("id", rawText "0x2")]),
      ("inner", .array [nestedInner])]) "int") matches .error .malformedValueCategory
#guard NestedMemberCallSyntax.admit
    (rawCallWithArguments "0x2" "0x1" "outer" "Outer *" "int"
      nestedInner (rawText "argument")) matches .error .unsupportedArguments
#guard NestedMemberCallSyntax.admit
    (rawCallWithMember (rawMemberWithDeclKind "FieldDecl" "0x2" "outer" "Outer *" nestedInner) "int")
    matches .error .unsupportedReceiver
#guard NestedMemberCallSyntax.admit
    (rawCallWithMember (rawMember "0x2" "0x1" "outer" "Outer *"
      (rawCallWithMember (rawMemberWithDeclKind "FieldDecl" "0x3" "inner" "Inner *"
        (rawRef "0x1" "Source *")) "Inner *")) "int")
    matches .error .unsupportedReceiver
#guard NestedMemberCallSyntax.admit
    (rawCallWithMember (rawObject [
      ("kind", rawText "MemberExpr"), ("isArrow", .bool true), ("name", rawText "outer"),
      ("valueCategory", rawText "prvalue"),
      ("type", rawObject [("qualType", rawText "Outer *")]),
      ("referencedMemberDecl", rawObject [("id", rawText "0x2")]),
      ("inner", .array [nestedInner])]) "int") matches .error .unsupportedReceiver

private def receiverEvidence : CppTypeEvidence := .pointer (.record (h "Inner"))

private def temporaryStore : Option (ObjectStore × ObjectId) := do
  let (reserved, object) := ObjectStore.declareTemporary ObjectStore.empty receiverEvidence
  let live ← reserved.initializeObject object |>.toOption
  pure (live, object)

private def temporaryBinding : Option (NestedMemberCallBinding × ObjectStore × ObjectId) := do
  let evidence ← nestedSyntax
  let (store, object) ← temporaryStore
  let binding ← NestedMemberCall.bind evidence store object receiverEvidence true |>.toOption
  pure (binding, store, object)

#guard temporaryBinding.isSome

private def successfulTemporaryCall : Bool :=
  match temporaryBinding with
  | some (binding, store, object) =>
      match NestedMemberCall.call binding store with
      | .ok (returned, returnedObject) => returned == store && returnedObject == object
      | .error _ => false
  | none => false

#guard successfulTemporaryCall

private def endedTemporaryRefusal : Bool :=
  match temporaryBinding with
  | some (binding, store, _) =>
      match NestedMemberCall.endTemporaryReceiver binding store with
      | .error _ => false
      | .ok ended => match NestedMemberCall.call binding ended with
          | .error (.receiverOutsideLifetime .lifetimeEnded) => true
          | _ => false
  | none => false

#guard endedTemporaryRefusal

private def extendedReferenceWitness : Bool :=
  match temporaryBinding with
  | some (binding, store, object) =>
      match NestedMemberCall.extendReferenceReceiver binding store with
      | .error _ => false
      | .ok extended =>
          (extended.object? object).map (·.duration) == some .extendedTemporary &&
          (match NestedMemberCall.endTemporaryReceiver binding extended with
          | .error (.receiverOutsideLifetime .notTemporaryStorage) => true
          | _ => false) &&
          match NestedMemberCall.endExtendedReceiver binding extended with
          | .error _ => false
          | .ok ended => match NestedMemberCall.call binding ended with
              | .error (.receiverOutsideLifetime .lifetimeEnded) => true
              | _ => false
  | none => false

#guard extendedReferenceWitness

private def constReceiverRefusal : Bool :=
  match nestedSyntax with
  | none => false
  | some evidence =>
      let evidence := {evidence with innerResultType := "const Inner *"}
      let evidence := {evidence with outerReceiverType := "const Inner *"}
      let (reserved, object) := ObjectStore.declareTemporary ObjectStore.empty
        (.qualified true false receiverEvidence)
      match reserved.initializeObject object with
      | .error _ => false
      | .ok store => match NestedMemberCall.bind evidence store object
          (.qualified true false receiverEvidence) false with
          | .error .nonConstMethodOnConstReceiver => true
          | _ => false

#guard constReceiverRefusal

private def missingReceiverRefusal : Bool :=
  match nestedSyntax with
  | none => false
  | some evidence => match NestedMemberCall.bind evidence ObjectStore.empty 4
      receiverEvidence true with
      | .error (.missingObject 4) => true
      | _ => false

private def uninitializedReceiverRefusal : Bool :=
  match nestedSyntax with
  | none => false
  | some evidence =>
      let (store, object) := ObjectStore.declareTemporary ObjectStore.empty receiverEvidence
      match NestedMemberCall.bind evidence store object receiverEvidence true with
      | .error .receiverNotInitialized => true
      | _ => false

private def releasedReceiverRefusal : Bool :=
  match nestedSyntax with
  | none => false
  | some evidence =>
      let (reserved, object) := ObjectStore.allocate ObjectStore.empty .dynamic receiverEvidence
      match reserved.beginLifetime object with
      | .error _ => false
      | .ok started => match started.initializeObject object with
          | .error _ => false
          | .ok initialized => match initialized.endLifetime object with
              | .error _ => false
              | .ok ended => match ended.releaseStorage object with
                  | .error _ => false
                  | .ok released =>
                      match NestedMemberCall.bind evidence released object
                        receiverEvidence true with
                      | .error (.receiverOutsideLifetime .storageReleased) => true
                      | _ => false

#guard missingReceiverRefusal
#guard uninitializedReceiverRefusal
#guard releasedReceiverRefusal

private def inconsistentEvidenceRefusal : Bool :=
  match nestedSyntax with
  | none => false
  | some evidence =>
      match NestedMemberCall.bind {evidence with outerReceiverType := "Wrong *"}
          ObjectStore.empty 4 receiverEvidence true with
      | .error .resultTypeMismatch => true
      | .error .receiverTypeMismatch => true
      | _ => false

#guard inconsistentEvidenceRefusal

def nestedMemberCallSemanticsWitness : Bool :=
  successfulTemporaryCall && endedTemporaryRefusal && extendedReferenceWitness &&
    constReceiverRefusal && missingReceiverRefusal && uninitializedReceiverRefusal &&
    releasedReceiverRefusal && inconsistentEvidenceRefusal

#guard nestedMemberCallSemanticsWitness

end LeanModels.Cpp.NestedMemberCallTests
