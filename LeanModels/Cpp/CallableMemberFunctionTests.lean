import LeanModels.Cpp.CallableMemberFunction

namespace LeanModels.Cpp.CallableMemberFunctionTests

private def h (value : String) : FrontendHandle := ⟨value⟩
private def text (value : String) : Raw := .string value
private def nat (value : Nat) : Raw := .number (toString value)
private def object (fields : List (String × Raw)) : Raw := .object fields

private def owner : FrontendHandle := h "0xa"
private def method : FrontendHandle := h "0xc"
private def field : FrontendHandle := h "0xb"

private def thisRaw : Raw := object [
  ("kind", text "CXXThisExpr"), ("inner", .array [])]

private def memberRaw : Raw := object [
  ("kind", text "MemberExpr"), ("isArrow", .bool true),
  ("valueCategory", text "lvalue"), ("name", text "value"),
  ("referencedMemberDecl", text field.value),
  ("type", object [("qualType", text "int")]),
  ("inner", .array [thisRaw])]

private def castRaw : Raw := object [
  ("kind", text "ImplicitCastExpr"), ("castKind", text "LValueToRValue"),
  ("inner", .array [memberRaw])]

private def returnRaw : Raw := object [
  ("kind", text "ReturnStmt"), ("inner", .array [castRaw])]

private def bodyRaw : Raw := object [
  ("kind", text "CompoundStmt"), ("inner", .array [returnRaw])]

private def methodRaw : Raw := object [
  ("id", text method.value), ("kind", text "CXXMethodDecl"),
  ("name", text "read"), ("parentDeclContextId", text owner.value),
  ("inner", .array [bodyRaw])]

private def rawWithField (raw : Raw) (name : String) (value : Raw) : Raw :=
  match raw with
  | .object fields => .object (fields.map fun entry =>
      if entry.1 == name then (name, value) else entry)
  | raw => raw

private def rawWithFieldOrAppend (raw : Raw) (name : String) (value : Raw) : Raw :=
  match raw with
  | .object fields =>
      if fields.any (fun entry => entry.1 == name) then
        rawWithField raw name value
      else .object (fields ++ [(name, value)])
  | raw => raw

private def ownerRaw : Raw := object [
  ("id", text owner.value), ("kind", text "CXXRecordDecl"), ("name", text "Box"),
  ("injected_class_name", .bool false), ("described_template", .null),
  ("template_specialization_kind", nat 0), ("described_template_api",
    text "CXXRecordDecl.getDescribedClassTemplate"),
  ("inner", .array [methodRaw])]

private def canonicalMethodRaw : Raw := rawWithField methodRaw "inner" (.array [])

private def definitionMethodRaw : Raw :=
  rawWithFieldOrAppend (rawWithField methodRaw "id" (text "0xd"))
    "previousDecl" (text method.value)

private def outOfLineOwnerRaw : Raw := rawWithField ownerRaw "inner"
  (.array [canonicalMethodRaw])

private def methodEvidence : Raw := object [
  ("id", text method.value), ("kind", text "CXXMethodDecl"),
  ("name", text "read"), ("canonical", text method.value),
  ("definition_api", text "FunctionDecl.isThisDeclarationADefinition"),
  ("method_parent", text owner.value),
  ("method_static_api", text "CXXMethodDecl.isStatic"),
  ("method_static", .bool false),
  ("method_shape_api", text "CXXMethodDecl receiver shape v1"),
  ("method_signature_api", text "FunctionDecl return and parameter projection v1"),
  ("definition", .bool true), ("body_present", .bool true),
  ("defaulted", .bool false), ("deleted_as_written", .bool false),
  ("function_has_skipped_body", .bool false),
  ("function_has_skipped_body_api", text "FunctionDecl.hasSkippedBody"),
  ("function_will_have_body", .bool false),
  ("function_will_have_body_api", text "FunctionDecl.willHaveBody"),
  ("function_has_defining_attr", .bool false),
  ("function_has_defining_attr_api", text "FunctionDecl.hasDefiningAttr"),
  ("function_late_template_parsed", .bool false),
  ("function_late_template_parsed_api", text "FunctionDecl.isLateTemplateParsed"),
  ("function_explicitly_defaulted", .bool false),
  ("function_explicitly_defaulted_api", text "FunctionDecl.isExplicitlyDefaulted"),
  ("function_attribute_count", nat 0),
  ("function_attribute_count_api", text "Decl.hasAttrs/Decl.getAttrs.size"),
  ("own_body_kind", text "CompoundStmt"), ("own_body_owner", text method.value),
  ("own_body_api", text "FunctionDecl.getBody"),
  ("function_templated_kind", nat 0),
  ("function_templated_kind_api", text "FunctionDecl.getTemplatedKind"),
  ("template_specialization_kind", nat 0),
  ("template_specialization_kind_api", text "FunctionDecl.getTemplateSpecializationKind"),
  ("method_const", .bool true), ("method_volatile", .bool false),
  ("method_virtual", .bool false), ("method_pure", .bool false),
  ("method_variadic", .bool false), ("method_exception_spec", nat 0),
  ("method_ref_qualifier", nat 0), ("method_parameter_types", .array []),
  ("method_result_type", object [("kind", text "builtin"), ("name", text "int")])]

private def canonicalMethodEvidence : Raw :=
  rawWithFieldOrAppend
    (rawWithFieldOrAppend
      (rawWithFieldOrAppend
        (rawWithFieldOrAppend methodEvidence "id" (text method.value))
        "definition" (.bool false))
      "body_present" (.bool false))
    "own_body_kind" .null
  |> fun raw => rawWithField raw "own_body_owner" .null

private def definitionMethodEvidence : Raw :=
  rawWithFieldOrAppend (rawWithField methodEvidence "id" (text "0xd"))
    "own_body_owner" (text "0xd")

private def fieldEvidence : Raw := object [
  ("id", text field.value), ("kind", text "FieldDecl"),
  ("canonical", text field.value), ("semantic_context", text owner.value),
  ("field_parent", text owner.value)]

private def fieldTypeEvidence : Raw := object [
  ("type_api", text "Clang::QualType structured type projection v1"),
  ("occurrence", text field.value), ("canonical", text field.value),
  ("type", object [("kind", text "builtin"), ("name", text "int")])]

private def declarationRow (id kind canonical : String) (raw : Raw)
    (semantic lexical : Option String) : DeclarationEvidenceRow := {
  ordinal := 0, id := h id, kind, canonical := h canonical,
  previous := none, semanticContext := semantic.map h, lexicalContext := lexical.map h,
  implicit := false, dependentContext := false, owningModule := none,
  functionShape := none, raw }

private def probe : DeclarationProbe := {
  ast := object [("id", text "0x1"), ("kind", text "TranslationUnitDecl"),
    ("inner", .array [ownerRaw])],
  metadata := object [
    ("type_evidence_api", text "Clang::QualType structured type projection v1"),
    ("type_evidence", .array [fieldTypeEvidence])],
  declarations := [
    declarationRow "0x1" "TranslationUnitDecl" "0x1"
      (object [("id", text "0x1"), ("kind", text "TranslationUnitDecl")]) none none,
    declarationRow owner.value "CXXRecordDecl" owner.value ownerRaw
      (some "0x1") (some "0x1"),
    declarationRow method.value "CXXMethodDecl" method.value methodEvidence
      (some owner.value) (some owner.value),
    declarationRow field.value "FieldDecl" field.value fieldEvidence (some owner.value) (some owner.value)] }

private def outOfLineProbe : DeclarationProbe := {
  ast := object [
    ("id", text "0x1"), ("kind", text "TranslationUnitDecl"),
    ("inner", .array [outOfLineOwnerRaw, definitionMethodRaw])],
  metadata := probe.metadata,
  declarations := [
    declarationRow "0x1" "TranslationUnitDecl" "0x1"
      (object [("id", text "0x1"), ("kind", text "TranslationUnitDecl")]) none none,
    declarationRow owner.value "CXXRecordDecl" owner.value outOfLineOwnerRaw
      (some "0x1") (some "0x1"),
    declarationRow method.value "CXXMethodDecl" method.value canonicalMethodEvidence
      (some owner.value) (some owner.value),
    {declarationRow "0xd" "CXXMethodDecl" method.value definitionMethodEvidence
      (some owner.value) (some "0x1") with previous := some method},
    declarationRow field.value "FieldDecl" field.value fieldEvidence
      (some owner.value) (some owner.value)] }

#guard admitCallableMemberFunction probe [0, 0] matches .ok _
#guard ((admitCallableMemberFunction probe [0, 0]).toOption.map
    (fun admitted => (admitted.profile.method, admitted.body.field.owner,
      admitted.body.field.field))) == some (method, owner, field)
#guard admitCallableMemberFunction probe [0] matches .error _

#guard admitCallableMemberFunction outOfLineProbe [1] matches .ok _
#guard ((admitCallableMemberFunction outOfLineProbe [1]).toOption.map
    (fun admitted => (admitted.profile.method, admitted.body.body.definition))) ==
    some (method, h "0xd")

private def staticProbe : DeclarationProbe := {probe with
  declarations := probe.declarations.map fun row =>
    if row.id == method then {row with raw := match row.raw with
      | .object fields => .object (fields.map fun entry =>
          if entry.1 == "method_static" then (entry.1, .bool true) else entry)
      | raw => raw}
    else row}

#guard admitCallableMemberFunction staticProbe [1] matches .error _

end LeanModels.Cpp.CallableMemberFunctionTests
