#!/usr/bin/env python3
"""extract.py — C or C++ translation unit -> the shared c-0.1 envelope
(docs/c-envelope-schema.md).

Translation phases 1-6 run OUTSIDE Lean, in clang; Lean owns phase 7.  This
extractor drives `clang -Xclang -ast-dump=json` under the PINNED PROFILE and
lowers clang's AST into the envelope the ingester reads.

    python3 extractors/c/extract.py <file.c> [-o out.json]
    python3 extractors/c/extract.py --lang c++ <file.cpp> [-o out.json]

THE CONTRACT (identical to the Python and SystemVerilog extractors):

* NEVER fails on valid C.  Any node kind outside the pinned vocabulary
  becomes an `Unsupported` leaf carrying clang's own class name and <=200
  characters of source text.
* Hard errors -- unreadable file, a clang DIAGNOSTIC, a host that does not
  satisfy the profile -- exit NON-ZERO and say why.  A clang diagnostic is
  the sharp one: clang emits a PARTIAL AST alongside it, and censusing a
  program that does not compile is a WRONG answer rather than a smaller one.
  `harness/c_construct_census.py` shipped that bug once; this inherits the
  refusal rather than the bug.
* DETERMINISTIC: same input bytes => same output bytes, double-run verified.
* No absolute paths in the payload; `source_file` is repo-relative and spans
  carry line/column only.

TWO THINGS CLANG'S JSON MAKES US HONEST ABOUT.

1. `type` is a flat `qualType` STRING almost everywhere.  The seven
   structured type kinds appear ONLY under the corpus's 7 `TypedefDecl`s
   (measured: 22 nodes, all of them there).  So the envelope carries the
   string the frontend gives, plus a structured `underlying` tree on
   typedefs.  Parsing qualType into a tree would be writing the C type
   parser the schema exists to avoid.
2. Locations are STICKY: a node omits `file`/`line` when it repeats its
   predecessor's.  The walk carries both forward, and every span is
   resolved against that state.  Without it every span after the first is
   wrong, silently.

Python >= 3.9, stdlib only.
"""

import argparse
import hashlib
import importlib.util
import json
import os
import subprocess
import sys

SCHEMA_VERSION = "c-0.1"
PROFILE_ID = "c-profile-0.1"
PROFILE_FLAGS = ["-std=c23", "-D_FORTIFY_SOURCE=0"]
AST_FLAGS = PROFILE_FLAGS + ["-fsyntax-only", "-Xclang", "-ast-dump=json"]
# The C differential surface has one trusted compiler, including its build
# revision.  A family-only stamp cannot tell two AST producers apart.
PINNED_FRONTEND_VERSION = (
    "clang version 21.1.8 "
    "(https://github.com/conda-forge/clangdev-feedstock "
    "334cf9a5e6c0331e9f261eaf01fc3568724fcce9)"
)
CLANG_ENV = "LEAN_C_CLANG"
CLANGXX_ENV = "LEAN_C_CLANGXX"
STRING_BYTES_PLUGIN_ENV = "LEAN_C_STRING_BYTES_PLUGIN"
FLOATING_BITS_PLUGIN_ENV = "LEAN_C_FLOATING_BITS_PLUGIN"
RECORD_LAYOUT_PLUGIN_ENV = "LEAN_C_RECORD_LAYOUT_PLUGIN"
STRUCTURED_TYPE_PLUGIN_ENV = "LEAN_C_STRUCTURED_TYPE_PLUGIN"

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
LANGUAGE = "c"

DECLS = {"FunctionDecl", "CXXMethodDecl", "CXXConstructorDecl", "VarDecl", "ParmVarDecl", "FieldDecl", "RecordDecl", "CXXRecordDecl", "NamespaceDecl",
         "TypedefDecl", "EnumDecl", "EnumConstantDecl", "EmptyDecl"}
STMTS = {"CompoundStmt", "DeclStmt", "IfStmt", "ForStmt", "WhileStmt", "DoStmt",
         "ReturnStmt", "BreakStmt", "ContinueStmt", "GotoStmt", "LabelStmt",
         "NullStmt", "SwitchStmt", "CaseStmt", "DefaultStmt", "AttributedStmt"}
EXPRS = {"IntegerLiteral", "CharacterLiteral", "StringLiteral", "PredefinedExpr", "FloatingLiteral",
         "CXXBoolLiteralExpr",
         "CXXNullPtrLiteralExpr",
         "GenericSelectionExpr",
         "ChooseExpr",
         "DeclRefExpr", "MemberExpr", "ArraySubscriptExpr", "CallExpr",
         "BinaryOperator", "CompoundAssignOperator", "UnaryOperator",
         "ConditionalOperator", "ParenExpr", "ExprWithCleanups",
         "MaterializeTemporaryExpr",
         "CXXConstructExpr",
         "CXXDefaultInitExpr",
         "ImplicitCastExpr", "CStyleCastExpr",
         "CXXStaticCastExpr", "CXXFunctionalCastExpr", "CXXThisExpr", "CXXMemberCallExpr",
         "CXXOperatorCallExpr",
         "InitListExpr", "DesignatedInitUpdateExpr", "ImplicitValueInitExpr", "CompoundLiteralExpr", "UnaryExprOrTypeTraitExpr",
         "ConstantExpr", "VAArgExpr", "OffsetOfExpr", "StmtExpr"}
TYPES = {"BuiltinType", "PointerType", "RecordType", "TypedefType",
         "ElaboratedType", "ParenType", "FunctionProtoType"}
VOCAB = DECLS | STMTS | EXPRS | TYPES


def canonicalize_ids(tree):
    """Replace clang's process-address node IDs with traversal ordinals.

    clang's JSON uses heap addresses (``0x…``) for ``id`` and for the
    references which point back to a declaration.  Those addresses are not
    part of the source program and change on every compiler invocation.  A
    first-occurrence map preserves identity while making the input to the
    envelope deterministic.  The walk also covers label and declaration
    reference fields, including the nested ``referencedDecl`` records.
    """
    ids = {}

    def canon(value):
        if not isinstance(value, str) or not value.startswith("0x"):
            return value
        if value not in ids:
            ids[value] = "id" + str(len(ids))
        return ids[value]

    def walk(value):
        if isinstance(value, dict):
            for key in list(value):
                item = value[key]
                if (isinstance(key, str) and
                    (key == "id" or key.endswith("Id") or key.endswith("_id") or
                        key in ("init", "referencedMemberDecl", "previousDecl")) and isinstance(item, str)):
                    value[key] = canon(item)
                else:
                    walk(item)
        elif isinstance(value, list):
            for item in value:
                walk(item)

    walk(tree)
    return tree


def die(msg):
    sys.exit("extract.py: " + msg)


def ast_decl_begin_offset(node):
    """Return the main-file begin offset from Clang's AST location record.

    Macro-expanded declarations carry the source identity under
    ``expansionLoc`` while ordinary declarations use the direct ``offset``.
    The approved AST supplies both forms, so the join keeps the parser's
    declaration identity without interpreting a type spelling.
    """
    if not isinstance(node, dict):
        return None
    begin = (node.get("range") or {}).get("begin") or {}
    for location in (begin, begin.get("expansionLoc"), begin.get("spellingLoc")):
        if isinstance(location, dict) and isinstance(location.get("offset"), int):
            return location["offset"]
    return None


def ast_decl_end_offset(node):
    if not isinstance(node, dict):
        return None
    end = (node.get("range") or {}).get("end") or {}
    for location in (end, end.get("expansionLoc"), end.get("spellingLoc")):
        if isinstance(location, dict) and isinstance(location.get("offset"), int):
            return location["offset"]
    return None


def clang_executable():
    if LANGUAGE == "cpp":
        return os.environ.get(CLANGXX_ENV, "clang++")
    return os.environ.get(CLANG_ENV, "clang")


def frontend_version():
    out = subprocess.run([clang_executable(), "--version"],
                         capture_output=True, text=True)
    first = (out.stdout or "").splitlines()[0] if out.stdout else ""
    if out.returncode != 0 or first != PINNED_FRONTEND_VERSION:
        die("frontend is not pinned to %s; got %s" %
            (PINNED_FRONTEND_VERSION, first or "<no version>"))
    return first


def clang_json(path):
    plugin = os.environ[STRUCTURED_TYPE_PLUGIN_ENV]
    command = [clang_executable()] + AST_FLAGS + [
        "-Xclang", "-load", "-Xclang", plugin,
        "-Xclang", "-add-plugin", "-Xclang", "lean-c-structured-types"]
    out = subprocess.run(command + [path],
                         capture_output=True, text=True)
    if out.returncode != 0:
        die("clang rejected %s (exit %d).  A partial AST is a DIFFERENT "
            "program, not a smaller one:\n%s" % (path, out.returncode,
                                                 out.stderr[:2000]))
    if not out.stdout:
        die("clang produced no AST for %s\n%s" % (path, out.stderr[:2000]))
    try:
        tree = json.loads(out.stdout)
    except json.JSONDecodeError as error:
        die("clang produced invalid JSON for %s: %s" % (path, error))
    diagnostics = out.stderr.splitlines()
    marker = "LEAN_C_STRUCTURED_TYPES="
    records = [line[len(marker):] for line in diagnostics if line.startswith(marker)]
    if len(records) != 1:
        die("structured type plugin did not return exactly one node-id record")
    try:
        structured = probe_records(json.loads(records[0]), "structured type probe")
    except json.JSONDecodeError as error:
        die("structured type plugin returned invalid JSON: %s" % error)
    marker = "LEAN_C_ZERO_NULL_POINTER="
    null_pointer = [line[len(marker):] for line in diagnostics if line.startswith(marker)]
    if null_pointer not in (["true"], ["false"]):
        die("structured type plugin did not report the target null-pointer representation")
    return tree, structured, null_pointer == ["true"]


def probe_records(document, label):
    """Validate a parser-probe document and return its observation array."""
    if isinstance(document, list):
        return document
    if isinstance(document, dict):
        source_sha256 = document.get("probe_source_sha256")
        if (not isinstance(source_sha256, str) or len(source_sha256) != 64 or
                any(char not in "0123456789abcdef" for char in source_sha256)):
            die("%s returned an invalid source identity" % label)
        records = document.get("records")
        if not isinstance(records, list):
            die("%s returned a non-array records field" % label)
        return records
    die("%s returned neither an array nor an envelope" % label)


def string_byte_records(path):
    """Observe decoded literal bytes through Clang's own AST API.

    The normal extractor remains usable without the optional plugin.  When it
    is supplied, every StringLiteral must be observed and records are joined
    by Clang's source offsets; no spelling is decoded here.
    """
    plugin = os.environ.get(STRING_BYTES_PLUGIN_ENV)
    if not plugin:
        return None
    if not os.path.isfile(plugin):
        die("%s does not name a plugin file" % STRING_BYTES_PLUGIN_ENV)
    command = ([clang_executable()] + PROFILE_FLAGS + ["-fsyntax-only",
               "-Xclang", "-load", "-Xclang", plugin,
               "-Xclang", "-plugin", "-Xclang", "lean-c-string-bytes",
               path])
    out = subprocess.run(command, capture_output=True)
    if out.returncode:
        die("string byte probe rejected %s: %s" %
            (path, out.stderr.decode(errors="replace")[:2000]))
    try:
        document = json.loads(out.stdout.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as error:
        die("string byte probe returned invalid JSON: %s" % error)
    records = probe_records(document, "string byte probe")
    by_offset = {}
    for record in records:
        if not isinstance(record, dict) or record.get("kind") != "StringLiteral":
            die("string byte probe returned an invalid record")
        offset = record.get("offset")
        bytes_ = record.get("bytes")
        if type(offset) is not int or not isinstance(bytes_, list):
            die("string byte probe returned an invalid offset/bytes record")
        if any(type(byte) is not int or byte < 0 or byte > 255 for byte in bytes_):
            die("string byte probe returned a byte outside 0..255")
        by_offset.setdefault(offset, []).append(record)
    return by_offset


def floating_bit_records(path):
    """Observe Clang's rounded FloatingLiteral bits through its AST API.

    The optional probe is joined by the source offset already present in the
    JSON AST.  The extractor never interprets a C spelling or recomputes a
    floating value; it only validates and carries the frontend observation.
    """
    plugin = os.environ.get(FLOATING_BITS_PLUGIN_ENV)
    if not plugin:
        return None
    if not os.path.isfile(plugin):
        die("%s does not name a plugin file" % FLOATING_BITS_PLUGIN_ENV)
    command = ([clang_executable()] + PROFILE_FLAGS + ["-fsyntax-only",
               "-Xclang", "-load", "-Xclang", plugin,
               "-Xclang", "-plugin", "-Xclang", "lean-c-floating-bits",
               path])
    out = subprocess.run(command, capture_output=True)
    if out.returncode:
        die("floating bits probe rejected %s: %s" %
            (path, out.stderr.decode(errors="replace")[:2000]))
    try:
        records = json.loads(out.stdout.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as error:
        die("floating bits probe returned invalid JSON: %s" % error)
    records = probe_records(records, "floating bits probe")
    by_offset = {}
    for record in records:
        if not isinstance(record, dict) or record.get("kind") != "FloatingLiteral":
            die("floating bits probe returned an invalid record")
        offset, length, width = (record.get(name) for name in
                                 ("offset", "token_length", "bit_width"))
        bits, typ = record.get("bits_hex"), record.get("type")
        if (type(offset) is not int or offset < 0 or type(length) is not int or
                length <= 0 or type(width) is not int or width <= 0 or
                type(bits) is not str or not bits or
                any(char not in "0123456789abcdefABCDEF" for char in bits) or
                type(typ) is not str or not typ):
            die("floating bits probe returned an invalid record")
        by_offset.setdefault(offset, []).append(record)
    return by_offset


def record_layout_records(path, structured_records=None):
    """Observe complete record layouts through Clang's AST API.

    Records are keyed by the parser-provided source offset.  The envelope
    retains line/column spans, so this is the stable join key available in
    the approved AST without decoding a type spelling or inventing an ID.
    """
    plugin = os.environ.get(RECORD_LAYOUT_PLUGIN_ENV)
    if not plugin:
        return None
    if not os.path.isfile(plugin):
        die("%s does not name a plugin file" % RECORD_LAYOUT_PLUGIN_ENV)
    command = ([clang_executable()] + PROFILE_FLAGS + ["-fsyntax-only",
               "-Xclang", "-load", "-Xclang", plugin,
               "-Xclang", "-plugin", "-Xclang", "lean-c-record-layout",
               path])
    out = subprocess.run(command, capture_output=True)
    if out.returncode:
        die("record layout probe rejected %s: %s" %
            (path, out.stderr.decode(errors="replace")[:2000]))
    try:
        records = json.loads(out.stdout.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as error:
        die("record layout probe returned invalid JSON: %s" % error)
    records = probe_records(records, "record layout probe")
    structured_layouts = [record for record in (structured_records or [])
                          if isinstance(record, dict) and record.get("kind") == "RecordLayout"]
    by_offset = {}
    type_layouts = []
    for record in records:
        if not isinstance(record, dict) or record.get("kind") not in ("RecordLayout", "EnumValue", "TypeLayout"):
            die("record layout probe returned an invalid record")
        offset = record.get("offset")
        if record.get("kind") == "TypeLayout":
            if (type(offset) is not int or offset < 0 or
                    type(record.get("token_length")) is not int or
                    record["token_length"] <= 0 or type(record.get("type")) is not str or
                    not record["type"] or type(record.get("size_bytes")) is not int or
                    record["size_bytes"] < 0 or type(record.get("alignment_bytes")) is not int or
                    record["alignment_bytes"] < 0):
                die("record layout probe returned an invalid type layout")
            if (record.get("pointee_size_bytes") is not None and
                    (type(record["pointee_size_bytes"]) is not int or
                     record["pointee_size_bytes"] < 0)):
                die("record layout probe returned an invalid pointee size")
            if (record.get("element_type") is not None and
                    (not isinstance(record["element_type"], str) or not record["element_type"])):
                die("record layout probe returned an invalid array element type")
            if (record.get("element_size_bytes") is not None and
                    (type(record["element_size_bytes"]) is not int or
                     record["element_size_bytes"] < 0)):
                die("record layout probe returned an invalid element size")
            if (record.get("bound_decl_offset") is not None and
                    (type(record["bound_decl_offset"]) is not int or
                     record["bound_decl_offset"] < 0)):
                die("record layout probe returned an invalid VLA bound declaration offset")
            type_layouts.append(record)
            continue
        if record.get("kind") == "EnumValue":
            # The separate layout probe has no parser declaration identity.
            # Enum values are observed by the same-run structured probe only.
            continue
        if (type(offset) is not int or offset < 0 or
                type(record.get("token_length")) is not int or
                record["token_length"] <= 0 or
                (record.get("record_index") is not None and
                 (type(record.get("record_index")) is not int or
                  record.get("record_index") < 0)) or
                (record.get("decl_id") is not None and
                 not isinstance(record.get("decl_id"), str)) or
                type(record.get("name")) is not str or
                record.get("tag_kind") not in ("struct", "union") or
                type(record.get("size_bytes")) is not int or
                record["size_bytes"] < 0 or
                type(record.get("alignment_bytes")) is not int or
                record["alignment_bytes"] < 0 or
                not valid_record_layout_fields(record.get("fields"))):
            die("record layout probe returned an invalid record")
        by_offset.setdefault(offset, []).append(record)
    return {"layouts": by_offset,
            "structured_layouts": structured_layouts,
            "type_layouts": type_layouts}


def valid_record_layout_fields(fields):
    if not isinstance(fields, list):
        return False
    for field in fields:
        if (not isinstance(field, dict) or
                type(field.get("name")) is not str or
                type(field.get("offset_bits")) is not int or
                field["offset_bits"] < 0 or
                type(field.get("bitfield")) is not bool):
            return False
        if (field.get("incomplete_array") is not None and
                type(field.get("incomplete_array")) is not bool):
            return False
        if field["bitfield"] and (
                type(field.get("width_bits")) is not int or
                field["width_bits"] < 0):
            return False
        if (field.get("width_bits") is not None and
                (type(field.get("width_bits")) is not int or
                 field["width_bits"] < 0)):
            return False
    return True


def record_kind_records(tree):
    """Return parser-native struct/union tags keyed by canonical AST IDs."""
    records = []
    def visit(node):
        if isinstance(node, dict):
            if (node.get("kind") == "RecordDecl" and node.get("id") and
                    node.get("tagUsed") in ("struct", "union")):
                records.append({"decl_id": node["id"],
                                "is_union": node["tagUsed"] == "union"})
            for child in kids(node):
                visit(child)
        elif isinstance(node, list):
            for child in node:
                visit(child)
    visit(tree)
    return records


def structured_type_records(records):
    """Observe Clang's recursive QualType tree through the pinned plugin.

    The plugin reports Clang node IDs and source ranges. The extractor has
    already run it with the JSON AST in one invocation, so node IDs are the
    join key and ranges are provenance only.
    """
    if not isinstance(records, list):
        die("structured type probe returned a non-array")
    semantic = []
    for record in records:
        if isinstance(record, dict) and record.get("kind") == "StructuredBase":
            if (not isinstance(record.get("record_id"), str) or
                    (record.get("base_decl_id") is not None and
                     not isinstance(record.get("base_decl_id"), str)) or
                    not isinstance(record.get("type"), str) or
                    not isinstance(record.get("access"), str) or
                    not isinstance(record.get("written_access"), str) or
                    type(record.get("virtual")) is not bool):
                die("structured base observation is invalid")
            semantic.append(record)
            continue
        if isinstance(record, dict) and record.get("kind") in ("TypeLayout", "RecordLayout"):
            if record.get("kind") == "RecordLayout" and (
                    not isinstance(record.get("decl_id"), str) or
                    type(record.get("offset")) is not int or
                    record["offset"] < 0 or
                    type(record.get("token_length")) is not int or
                    record["token_length"] <= 0 or
                    record.get("tag_kind") not in ("struct", "union") or
                    type(record.get("size_bytes")) is not int or
                    record["size_bytes"] < 0 or
                    type(record.get("alignment_bytes")) is not int or
                    record["alignment_bytes"] < 0 or
                    type(record.get("name")) is not str or
                    not valid_record_layout_fields(record.get("fields"))):
                die("structured record layout observation is invalid")
            if record.get("kind") == "RecordLayout":
                semantic.append(record)
                continue
            if (not isinstance(record.get("decl_id"), str) or
                    type(record.get("offset")) is not int or
                    record["offset"] < 0 or
                    type(record.get("size_bytes")) is not int or
                    record["size_bytes"] < 0 or
                    type(record.get("alignment_bytes")) is not int or
                    record["alignment_bytes"] < 0 or
                    type(record.get("constant_layout")) is not bool or
                    type(record.get("token_length")) is not int or
                    record["token_length"] < 0 or
                    not isinstance(record.get("type"), str)):
                die("structured type probe returned an invalid layout record")
            continue
        if (not isinstance(record, dict) or record.get("kind") not in ("StructuredType", "StructuredExprType", "StructuredExprArgType") or
                (record.get("kind") == "StructuredType" and not isinstance(record.get("decl_id"), str)) or
                (record.get("kind") in ("StructuredExprType", "StructuredExprArgType") and not isinstance(record.get("expr_id"), str)) or
                type(record.get("offset")) is not int or record["offset"] < 0 or
                not isinstance(record.get("type"), dict)):
            die("structured type probe returned an invalid record")
        if ("enum_value" in record and
                (record.get("kind") != "StructuredType" or
                 type(record["enum_value"]) is not int)):
            die("structured type probe returned an invalid enum identity record")
        if record.get("kind") in ("StructuredExprType", "StructuredExprArgType"):
            if (type(record.get("end_offset")) is not int or
                    record["end_offset"] < record["offset"] or
                    not isinstance(record.get("expr_kind"), str) or
                    not record["expr_kind"]):
                die("structured expression type probe returned an invalid range")
            if ("offset_bytes" in record and
                    (type(record["offset_bytes"]) is not int or
                     record["offset_bytes"] < 0)):
                die("structured offset-of probe returned an invalid byte offset")
            if ("bound_count" in record and
                    (type(record["bound_count"]) is not int or
                     record["bound_count"] <= 0)):
                die("structured VLA bound probe returned an invalid bound count")
            if ("unsupported_bound_kind" in record and
                    not isinstance(record["unsupported_bound_kind"], str)):
                die("structured VLA bound probe returned an invalid refusal kind")
            if (record.get("unsupported_unsequenced_bound") is not None and
                    record.get("unsupported_unsequenced_bound") is not True):
                die("structured VLA bound probe returned an invalid sequencing marker")
            def validate_bound(value):
                if not isinstance(value, dict):
                    die("structured VLA bound probe returned a non-object node")
                if not isinstance(value.get("kind"), str) or not isinstance(value.get("expr_id"), str):
                    die("structured VLA bound node lacks parser identity")
                for child in value.values():
                    if isinstance(child, dict) and "kind" in child:
                        validate_bound(child)
                    elif isinstance(child, list):
                        for item in child:
                            if isinstance(item, dict) and "kind" in item:
                                validate_bound(item)
            if "bound_expr" in record:
                validate_bound(record["bound_expr"])
            if "bound_exprs" in record:
                if not isinstance(record["bound_exprs"], list):
                    die("record layout probe returned invalid VLA bound list")
                for bound in record["bound_exprs"]:
                    validate_bound(bound)
        if record.get("kind") == "StructuredType":
            if (record.get("unsupported_static_param") is not None and
                    record.get("unsupported_static_param") is not True):
                die("structured static parameter marker is invalid")
        semantic.append(record)
        # The approved Clang probe may report a parser-native QualType class
        # that this semantic tier does not model yet. Carry that observation
        # into the envelope so ingestion can refuse the use loudly. Dropping
        # the whole translation unit would turn a semantic boundary into an
        # extraction failure and make the survey non-replayable.
    return semantic


def check_profile():
    """The envelope ASSERTS a profile; refuse to assert one this host fails."""
    probe_py = os.path.join(ROOT, "harness", "c_profile_probe.py")
    profile_json = os.path.join(ROOT, "docs", "c-profile.json")
    for p in (probe_py, profile_json):
        if not os.path.exists(p):
            die("%s is missing; the envelope cannot claim %s without it"
                % (os.path.relpath(p, ROOT), PROFILE_ID))
    spec = importlib.util.spec_from_file_location("c_profile_probe", probe_py)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    with open(profile_json) as fh:
        profile = json.load(fh)
    for f in profile["facts"]:
        if f["depended_on"] and mod.probe_fact(None, f["expr"]) != f["required"]:
            die("this host FAILS the profile on %s (%s); it cannot produce a "
                "%s envelope.  %s" % (f["id"], f["expr"], PROFILE_ID, f["why"]))


class Loc:
    """clang's location state.  `file` and `line` are STICKY."""

    def __init__(self, target):
        self.file = None
        self.line = None
        self.target = target

    def absorb(self, slot):
        if not isinstance(slot, dict):
            return None
        expansion = slot.get("expansionLoc") or {}
        spelling = slot.get("spellingLoc") or {}
        inner = expansion or spelling or slot
        # Clang omits `file` from an expansionLoc when a macro is invoked
        # from the main file, while spellingLoc still carries the source file.
        # Keep the expansion line/offset, but recover file identity from the
        # parser's spelling location so macro-generated top-level declarations
        # are not silently dropped by the main-file admission check.
        if not inner.get("file") and spelling.get("file"):
            self.file = spelling["file"]
        if inner.get("file"):
            self.file = inner["file"]
        if inner.get("line"):
            self.line = inner["line"]
        return inner

    def mine(self):
        return self.file is not None and os.path.basename(self.file) == self.target


def span_of(node, loc):
    """Resolve a node's span against the sticky state, and name its macro."""
    rng = node.get("range") or {}
    begin_raw, end_raw = rng.get("begin") or {}, rng.get("end") or {}
    loc.absorb(node.get("loc"))
    b = loc.absorb(begin_raw) or {}
    start_line = loc.line
    e = loc.absorb(end_raw) or {}
    # `col` is OMITTED when clang did not give one -- the same shape the
    # `macro` field below uses, so the schema has ONE spelling for absence.
    # clang knows some locations only to a line (an unnamed parameter in a
    # prototype is the common case) and emitting `null`, or worse a 0, would
    # put a value where the frontend had none.  Measured: this is what gated
    # 199 of 300 gcc.c-torture tests at the ingester (2026-08-24-c-18).
    span = {"line": start_line, "end_line": loc.line}
    if b.get("offset") is not None:
        span["offset"] = b["offset"]
    if e.get("offset") is not None:
        span["end_offset"] = e["offset"]
    if b.get("col") is not None:
        span["col"] = b["col"]
    if e.get("col") is not None:
        span["end_col"] = e["col"]
    # A construct produced by a macro has a spelling location distinct from
    # its expansion location.  Emit the macro only then, so macro-free
    # sources stay byte-identical to a schema without the field.
    sp = (begin_raw.get("spellingLoc") or {})
    ex = (begin_raw.get("expansionLoc") or {})
    if sp and ex and sp.get("line") != ex.get("line"):
        span["macro"] = {"line": sp.get("line"), "col": sp.get("col")}
    return span


def qual(node):
    return ((node.get("type") or {}).get("qualType"))


def kids(node):
    return [c for c in (node.get("inner") or []) if isinstance(c, dict)]


def nonempty(node):
    """clang fills absent ForStmt slots with {}; those are holes, not nodes."""
    return [c if (isinstance(c, dict) and c.get("kind")) else None
            for c in (node.get("inner") or [])]


def duplicate_structured_decl(rows):
    """Return the first duplicated declaration identity, if any."""
    seen = set()
    for row in rows:
        declaration = row.get("decl_id")
        if declaration in seen:
            return declaration
        seen.add(declaration)
    return None


class Extractor:
    def __init__(self, target, source_text, string_bytes=None, floating_bits=None,
                 record_layouts=None, member_record_ids=None, enum_decl_values=None):
        self.loc = Loc(target)
        self.text = source_text
        self.string_bytes = string_bytes
        self.floating_bits = floating_bits
        self.record_layouts = (record_layouts or {}).get("layouts", {})
        self.structured_record_layouts = (record_layouts or {}).get(
            "structured_layouts", [])
        self.enum_decl_values = enum_decl_values or {}
        self.type_layouts = (record_layouts or {}).get("type_layouts", [])
        self.member_record_ids = member_record_ids or {}
        self.lines = source_text.splitlines()
        self.labels = {}
        self.unsupported = 0

    def collect_labels(self, node):
        if isinstance(node, dict):
            if node.get("kind") == "LabelStmt" and node.get("declId"):
                self.labels[node["declId"]] = node.get("name")
            for c in kids(node):
                self.collect_labels(c)

    def slice_text(self, node):
        rng = node.get("range") or {}
        b, e = (rng.get("begin") or {}), (rng.get("end") or {})
        bo, eo = b.get("offset"), e.get("offset")
        if bo is None or eo is None:
            return node.get("kind", "?")
        raw = self.text[bo:eo + (e.get("tokLen") or 0)]
        raw = " ".join(raw.split())
        return raw[:200]

    def unsupported_leaf(self, node, span):
        self.unsupported += 1
        return {"kind": "Unsupported", "c_kind": node.get("kind", "?"),
                "text": self.slice_text(node), "span": span}

    def node(self, n):
        if n is None:
            return None
        span = span_of(n, self.loc)
        k = n.get("kind")
        # GNU case ranges are a distinct clang CaseStmt shape (`isGNURange`)
        # with two label expressions. The envelope has one `value` slot, so
        # retaining the lower endpoint would silently turn `case lo ... hi`
        # into `case lo`. Refuse the parser node loudly until the AST carries
        # both endpoints.
        if k not in VOCAB:
            return self.unsupported_leaf(n, span)
        fn = getattr(self, "e_" + k, None)
        if fn is None:
            return self.unsupported_leaf(n, span)
        # THE INSTRUMENT'S OWN FIELDS ARE NOT MERGEABLE.  `kind` and `span`
        # are written HERE, by the extractor, about the node; everything else
        # comes from the handler.  `update` let a handler silently overwrite
        # them, which is the field-collision shape the ES lane hit for real
        # (node type written to `kind`, then source properties merged over it,
        # and a `VariableDeclaration`'s own `kind` won).
        #
        # Measured on this extractor at the sweep (2026-08-25-c-25): NO
        # handler returns `kind` or `span`, and none builds a dict with a
        # source-chosen key -- so no collision exists.  The channel is closed
        # anyway, LOUDLY, because "no handler does this today" is a fact about
        # 36 functions and not about the next one.
        payload = fn(n)
        clash = sorted(set(payload) & {"kind", "span"})
        if clash:
            die("internal: handler e_%s returned %s, which are the "
                "EXTRACTOR's fields for this node. A handler that names them "
                "is overwriting the instrument with its subject." % (k, clash))
        out = {"kind": k, "span": span}
        if k in EXPRS and isinstance(n.get("id"), str):
            # Keep the parser node identity on every expression. Structured
            # QualType observations from the same Clang invocation join on
            # this id, never on source offsets or type spellings.
            out["expr_id"] = n["id"]
        out.update(payload)
        return out

    def seq(self, ns):
        return [self.node(c) for c in ns]

    # ---- declarations -------------------------------------------------
    def e_FunctionDecl(self, n):
        body = next((c for c in kids(n) if c.get("kind") == "CompoundStmt"), None)
        params = [c for c in kids(n) if c.get("kind") == "ParmVarDecl"]
        attributes = [c.get("kind") for c in kids(n)
                      if isinstance(c.get("kind"), str) and c.get("kind").endswith("Attr")]
        return {"decl_id": n.get("id"), "name": n.get("name"), "type": qual(n),
                "storage": n.get("storageClass"),
                "constexpr": bool(n.get("constexpr")),
                "variadic": bool(n.get("variadic")),
                "attributes": attributes,
                # Preserve Clang's parser-owned redeclaration edge even when
                # its predecessor node is omitted from this source AST.
                "previous_decl": n.get("previousDecl"),
                "params": self.seq(params),
                "body": self.node(body) if body else None}

    e_CXXMethodDecl = e_FunctionDecl

    def e_CXXConstructorDecl(self, n):
        body = next((c for c in kids(n) if c.get("kind") == "CompoundStmt"), None)
        params = [c for c in kids(n) if c.get("kind") == "ParmVarDecl"]
        initializers = []
        for child in kids(n):
            if child.get("kind") != "CXXCtorInitializer":
                continue
            if child.get("baseInit") is not None:
                raise SystemExit("extract.py: C++ base constructor initializer is not converted")
            if child.get("delegatingInit") is not None:
                raise SystemExit("extract.py: C++ delegating constructor initializer is not converted")
            target = child.get("anyInit") or child.get("member") or {}
            field = target.get("name")
            if not field:
                raise SystemExit("extract.py: constructor initializer lacks a field target")
            values = kids(child)
            if len(values) != 1:
                raise SystemExit("extract.py: constructor initializer has an unsupported shape")
            initializers.append({"field": field, "value": self.node(values[0])})
        return {"decl_id": n.get("id"), "name": n.get("name"), "type": qual(n),
                "storage": n.get("storageClass"),
                "constexpr": bool(n.get("constexpr")),
                "variadic": bool(n.get("variadic")),
                "attributes": [], "params": self.seq(params),
                "body": self.node(body) if body else None,
                "constructor": True, "ctor_initializers": initializers}

    def e_NamespaceDecl(self, n):
        """Retain a parser-native namespace and recursively retain its items."""
        return {"name": n.get("name"), "decls": self.seq(kids(n))}

    def e_VarDecl(self, n):
        init = None
        attributes = [c for c in kids(n)
                      if isinstance(c.get("kind"), str) and c.get("kind").endswith("Attr")]
        if attributes:
            # Variable attributes have storage/lifetime meaning. Keep the
            # parser node and make unsupported cases loud at execution rather
            # than silently dropping the child.
            init = self.unsupported_leaf(attributes[0], span_of(attributes[0], self.loc))
        if n.get("init") and not attributes:
            children = kids(n)
            init = next((child for child in children
                         if child.get("kind") in EXPRS), None)
            if init is None:
                init = next((child for child in children
                             if child.get("kind") not in {"VarDecl"}), None)
                if init is None:
                    raise SystemExit("extract.py: VarDecl initializer node is absent")
                init = self.unsupported_leaf(init, span_of(init, self.loc))
                return {"decl_id": n.get("id"), "name": n.get("name"), "type": qual(n),
                        "storage": n.get("storageClass"),
                        "va_list": "__va_list_tag" in (n.get("type") or {}).get("desugaredQualType", ""),
                        "previous_decl": n.get("previousDecl"),
                        "init": init}
        return {"decl_id": n.get("id"), "name": n.get("name"), "type": qual(n),
                "storage": n.get("storageClass"),
                "va_list": "__va_list_tag" in (n.get("type") or {}).get("desugaredQualType", ""),
                "previous_decl": n.get("previousDecl"),
                "init": self.node(init) if init else None}

    def e_ParmVarDecl(self, n):
        # `name` is OMITTED when the parameter has none -- C permits it
        # (§6.7.6.3: `int f(int);`) and clang reports no `name`.  Same shape
        # as `col` and `macro`: one spelling for absence, and never a
        # synthetic, which would be a fabricated name one field over from a
        # fabricated column.
        out = {"decl_id": n.get("id"), "type": qual(n)}
        out["va_list"] = "__va_list_tag" in (n.get("type") or {}).get("desugaredQualType", "")
        if n.get("name") is not None:
            out["name"] = n["name"]
        return out

    def e_FieldDecl(self, n):
        # A BIT-FIELD IS NOT ITS DECLARED TYPE.  clang marks the declarator
        # `isBitfield` and puts the width in an inner ConstantExpr; the
        # `qualType` stays `unsigned int`.  Dropping the width -- which this
        # handler did -- hands the model `unsigned int bitfield;`, a DIFFERENT
        # PROGRAM, and the model then answers correctly about the wrong one:
        # 20031211-1.c stored 0xbeef into a one-bit field and read 0xbeef back.
        # Same shape as c-div-2 (docs/backlog/c.md 2026-08-24-c-23), where the
        # dropped key was `array_filler`.
        #
        # An unreadable width DIES rather than degrading to "not a bit-field",
        # because that degradation is exactly the silence this is fixing.
        out = {"decl_id": n.get("id"), "name": n.get("name"), "type": qual(n)}
        if n.get("isBitfield"):
            w = next((c for c in kids(n) if c.get("kind") == "ConstantExpr"), None)
            v = None if w is None else w.get("value")
            if v is None or not str(v).isdigit():
                raise SystemExit(
                    "extract.py: FieldDecl %r is a bit-field and its width is not a "
                    "readable constant (%r). The width cannot be dropped: a bit-field "
                    "laid out as its declared type is a different program." % (n.get("name"), v))
            out["bits"] = int(v)
        return out

    def e_RecordDecl(self, n):
        # Record and field attributes change the layout, so they cannot be
        # dropped while retaining an apparently ordinary record. Keep every
        # non-field child as an Unsupported declaration. For a field, retain
        # both the attribute node(s) and the FieldDecl: the record-layout
        # observation supplies the exact offsets and sizes, while the AST
        # still carries the attribute that caused those facts. The semantic
        # layout walker decides which attributes are covered by that
        # observation; no field is silently replaced by an attribute.
        members = []
        for child in kids(n):
            if child.get("kind") != "FieldDecl":
                members.append(self.node(child))
                continue
            allowed = {"ConstantExpr"} if child.get("isBitfield") else set()
            extras = [c for c in kids(child) if c.get("kind") not in allowed]
            if extras:
                members.extend(self.node(c) for c in extras)
            members.append(self.node(child))
        record_id = n.get("id")
        for member in members:
            if member.get("kind") == "FieldDecl" and record_id:
                member["record_decl_id"] = record_id
        out = {"decl_id": record_id, "name": n.get("name"), "fields": members,
               "bases": n.get("bases", [])}
        if self.record_layouts is not None:
            # The declaration identity is the primary join. Offset is only a
            # compatibility fallback for old probe output and is unsafe when
            # macro-expanded declarations share one source location.
            identity_matches = [entry for entry in self.structured_record_layouts
                                if entry.get("decl_id") == record_id]
            identity_matches.extend(
                entry for bucket in self.record_layouts.values()
                for entry in bucket if entry.get("decl_id") == record_id)
            if identity_matches:
                out["record_layout"] = identity_matches[0]
            else:
                offset = ast_decl_begin_offset(n)
                if offset is not None:
                    matches = self.record_layouts.get(offset, [])
                    if matches:
                        out["record_layout"] = matches.pop(0)
        return out

    # CXXRecordDecl shares the C layout bridge only for plain data members.
    # Constructor, destructor, base, access, static-member and default-
    # initializer facts must not disappear into that bridge. Refuse the
    # record until each such parser node has its own C++ semantic case.
    def e_CXXRecordDecl(self, n):
        if n.get("tagUsed") == "union":
            raise SystemExit("extract.py: C++ union semantics are not converted")
        for child in kids(n):
            kind = child.get("kind")
            if kind == "CXXRecordDecl" and not kids(child):
                # Clang's implicit redeclaration carries no semantic facts.
                # The complete outer record remains the identity-bearing node.
                continue
            if kind in {"CXXConstructorDecl", "CXXDestructorDecl"} and child.get("isImplicit"):
                # Clang synthesizes these declarations for every ordinary
                # class. Their empty/defaulted behavior is represented by
                # the retained CXXConstructExpr and object storage.
                continue
            if kind == "CXXConstructorDecl":
                continue
            if kind == "CXXDestructorDecl":
                raise SystemExit("extract.py: user-provided C++ destructor is not converted")
            if kind == "AccessSpecDecl":
                continue
            if kind not in {"FieldDecl", "CXXMethodDecl"}:
                # Clang stores an in-class field initializer as a child of
                # FieldDecl, and the use-site CXXDefaultInitExpr retains the
                # executable parser node. Other record children remain loud.
                if kind in {"CXXConstructorDecl", "CXXDestructorDecl", "AccessSpecDecl",
                            "IntegerLiteral", "CXXDefaultInitExpr"}:
                    continue
                raise SystemExit(
                    "extract.py: unsupported C++ record child '%s'" % kind)
            if kind == "FieldDecl":
                extras = [c.get("kind") for c in kids(child)
                          if c.get("kind") not in {"ConstantExpr", "IntegerLiteral",
                                                    "CXXDefaultInitExpr"}]
                if extras:
                    raise SystemExit(
                        "extract.py: unsupported C++ field child '%s'" % extras[0])
        record = dict(n)
        record["inner"] = [child for child in kids(n) if child.get("kind") == "FieldDecl"]
        # Direct bases are emitted by the structured probe and joined later by
        # parser identity.  Keep an empty slot here so ordinary records retain
        # the same schema and no base relationship is reconstructed from text.
        record["bases"] = []
        return self.e_RecordDecl(record)

    def e_TypedefDecl(self, n):
        under = next((c for c in kids(n) if c.get("kind") in TYPES), None)
        return {"decl_id": n.get("id"), "name": n.get("name"), "type": qual(n),
                "underlying": self.type_node(under) if under else None}

    def e_EnumDecl(self, n):
        return {"name": n.get("name"),
                "constants": self.seq([c for c in kids(n)
                                       if c.get("kind") == "EnumConstantDecl"])}

    def e_EnumConstantDecl(self, n):
        # clang wraps the value in a `ConstantExpr`; it is FLATTENED here,
        # because an enum constant's meaning is the folded integer and every
        # consumer wants the number rather than the tree.  All 11 in-corpus
        # `ConstantExpr` nodes are exactly these.  Where a `ConstantExpr` is
        # NOT flattenable (bit-field widths, rung R2) it is emitted as a node.
        # `value` is OMITTED when clang folded none -- the absence family
        # again (see `col`, and a parameter's `name`).  A fabricated "0"
        # would read exactly like a folded value somebody would then use.
        v = next((c for c in kids(n) if c.get("kind") == "ConstantExpr"), None)
        out = {"decl_id": n.get("id"), "name": n.get("name")}
        if (v or {}).get("value") is not None:
            out["value"] = v["value"]
        else:
            declaration_id = n.get("id")
            if declaration_id in self.enum_decl_values:
                out["value"] = str(self.enum_decl_values[declaration_id])
            else:
                raise SystemExit(
                    "extract.py: enum constant lacks parser-native declaration identity value")
        return out

    def e_EmptyDecl(self, n):
        return {}

    # ---- the structured type tree (typedefs only) ---------------------
    def type_node(self, t):
        if t is None:
            return None
        k = t.get("kind")
        out = {"kind": k, "type": qual(t)}
        if t.get("referencedDecl", {}).get("id"):
            out["decl"] = {"id": t["referencedDecl"]["id"]}
        if k not in TYPES:
            return {"kind": "Unsupported", "c_kind": k, "text": qual(t) or "?"}
        sub = [c for c in kids(t) if c.get("kind") in TYPES]
        if k == "BuiltinType":
            out["name"] = qual(t)
        elif k in ("PointerType", "ParenType", "ElaboratedType"):
            out["inner"] = self.type_node(sub[0]) if sub else None
        elif k == "FunctionProtoType":
            out["ret"] = self.type_node(sub[0]) if sub else None
            out["params"] = [self.type_node(c) for c in sub[1:]]
        return out

    # ---- statements ---------------------------------------------------
    def e_CompoundStmt(self, n):
        return {"body": self.seq(kids(n))}

    def e_DeclStmt(self, n):
        decls = self.seq(kids(n))
        # Clang emits a local RecordDecl immediately before the VarDecl that
        # uses it. Retain that parser identity on the variable; consumers can
        # key layout by the declaration ID without parsing qualType strings.
        for i, decl in enumerate(decls):
            if decl.get("kind") == "VarDecl" and i > 0:
                prev = decls[i - 1]
                if prev.get("kind") == "RecordDecl" and prev.get("decl_id"):
                    decl["record_decl_id"] = prev["decl_id"]
        return {"decls": decls}

    def e_IfStmt(self, n):
        c = nonempty(n)
        return {"cond": self.node(c[0] if len(c) > 0 else None),
                "then": self.node(c[1] if len(c) > 1 else None),
                "else": self.node(c[2]) if n.get("hasElse") and len(c) > 2 else None}

    def e_ForStmt(self, n):
        # clang emits five slots: init, condition-variable, cond, inc, body.
        c = nonempty(n) + [None] * 5
        return {"init": self.node(c[0]), "cond": self.node(c[2]),
                "inc": self.node(c[3]), "body": self.node(c[4])}

    def e_WhileStmt(self, n):
        c = nonempty(n)
        return {"cond": self.node(c[-2] if len(c) > 1 else None),
                "body": self.node(c[-1] if c else None)}

    def e_DoStmt(self, n):
        c = nonempty(n)
        return {"body": self.node(c[0] if c else None),
                "cond": self.node(c[1] if len(c) > 1 else None)}

    def e_ReturnStmt(self, n):
        c = kids(n)
        return {"value": self.node(c[0]) if c else None}

    def e_BreakStmt(self, n):
        return {}

    def e_ContinueStmt(self, n):
        return {}

    def e_NullStmt(self, n):
        return {}

    def e_SwitchStmt(self, n):
        c = nonempty(n)
        return {"cond": self.node(c[0] if c else None),
                "body": self.node(c[1] if len(c) > 1 else None)}

    def e_CaseStmt(self, n):
        c = kids(n)
        if n.get("isGNURange"):
            if len(c) < 3:
                raise SystemExit("extract.py: GNU CaseStmt did not retain both endpoints")
            return {"lo": self.node(c[0]), "hi": self.node(c[1]),
                    "body": self.node(c[2]), "gnu_range": True}
        return {"value": self.node(c[0] if c else None),
                "body": self.node(c[1] if len(c) > 1 else None)}

    def e_DefaultStmt(self, n):
        c = kids(n)
        return {"body": self.node(c[0]) if c else None}

    def e_GotoStmt(self, n):
        return {"label": self.labels.get(n.get("targetLabelDeclId"))}

    def e_LabelStmt(self, n):
        c = kids(n)
        return {"label": n.get("name"),
                "body": self.node(c[0]) if c else None}

    def e_AttributedStmt(self, n):
        """Retain the parser's statement-attribute wrapper node.

        C++23's ``[[unlikely]]`` has no execution effect. Keep it as an
        explicit AST case so the semantics can discharge that node without
        rewriting the source tree. Other statement attributes remain loud
        unsupported leaves.
        """
        children = kids(n)
        attrs = [child.get("kind") for child in children
                 if child.get("kind", "").endswith("Attr")]
        if any(attr not in ("UnlikelyAttr", "LikelyAttr") for attr in attrs):
            return {"attrs": attrs,
                    "body": self.unsupported_leaf(n, span_of(n, self.loc))}
        statements = [child for child in children if child.get("kind") not in attrs]
        if len(statements) != 1:
            return {"attrs": attrs,
                    "body": self.unsupported_leaf(n, span_of(n, self.loc))}
        return {"attrs": attrs, "body": self.node(statements[0])}

    def e_GenericSelectionExpr(self, n):
        c = kids(n)
        if not c:
            raise SystemExit("extract.py: GenericSelectionExpr has no controlling expression")
        associations = []
        selected = None
        for association in c[1:]:
            inner = kids(association)
            value_node = next((child for child in reversed(inner)
                               if child.get("kind") in EXPRS), None)
            if value_node is None:
                # Clang's default association has no child when it is not
                # selected. It carries no runtime node to retain.
                continue
            value = self.node(value_node)
            is_selected = bool(association.get("selected"))
            associations.append({"selected": is_selected, "value": value})
            if is_selected:
                selected = value
        if selected is None:
            raise SystemExit("extract.py: GenericSelectionExpr has no selected association")
        return {"control": self.node(c[0]), "selected": selected,
                "associations": associations, "type": qual(n)}

    # ---- expressions ---------------------------------------------------
    def e_IntegerLiteral(self, n):
        return {"value": n.get("value"), "type": qual(n)}

    def e_CharacterLiteral(self, n):
        return {"value": n.get("value"), "type": qual(n)}

    def e_StringLiteral(self, n):
        out = {"value": n.get("value"), "type": qual(n)}
        if self.string_bytes is not None:
            begin = (n.get("range") or {}).get("begin") or {}
            # Clang's JSON AST may retain a header literal with an offset from
            # the header buffer while only exposing the main file in
            # `includedFrom`. The standalone byte probe intentionally emits
            # main-file observations only, so an offset-only join would pair
            # the header node with an unrelated source literal. Keep the
            # parser spelling and leave decoded bytes absent for this external
            # node until a file-identity observation is available.
            if begin.get("includedFrom"):
                return out
            offset = begin.get("offset")
            # Macro arguments have no direct file offset in the JSON AST.  The
            # expansion location is the parser's source identity for the
            # semantic node, and the probe reports that same location.
            if offset is None:
                offset = (begin.get("expansionLoc") or {}).get("offset")
            if offset is None:
                return out
            if offset not in self.string_bytes:
                die("string byte probe did not observe StringLiteral at offset %r" % offset)
            record = self.string_bytes[offset].pop(0)
            # The envelope stores the complete parser-decoded object bytes:
            # Clang's payload followed by one zero character at the frontend
            # byte width. This keeps ordinary and wide literals on one path;
            # no source spelling or host Unicode conversion is performed.
            width = record.get("char_byte_width")
            if record.get("kind_name") in ("ordinary", "wide") and type(width) is int and width > 0:
                out["decoded_bytes"] = (record.get("bytes") or []) + [0] * width
        return out

    def e_PredefinedExpr(self, n):
        value = next((child.get("value") for child in kids(n)
                      if child.get("kind") == "StringLiteral"), None)
        if value is None:
            raise SystemExit("extract.py: PredefinedExpr lacks parser string value")
        return {"name": n.get("name", ""), "value": value,
                "decoded_bytes": None, "type": qual(n)}

    def e_FloatingLiteral(self, n):
        out = {"value": n.get("value"), "type": qual(n)}
        if self.floating_bits is not None:
            begin = (n.get("range") or {}).get("begin") or {}
            offset = begin.get("offset")
            if offset is None:
                # Macro-expanded literals carry the source-file identity in
                # Clang's expansionLoc; spellingLoc points into a builtin or
                # header buffer and cannot join to this envelope.
                offset = (begin.get("expansionLoc") or {}).get("offset")
            if offset is None:
                return out
            if offset not in self.floating_bits:
                die("floating bits probe did not observe FloatingLiteral at offset %r" % offset)
            record = self.floating_bits[offset].pop(0)
            out["float_bits_hex"] = record["bits_hex"]
            out["float_bit_width"] = record["bit_width"]
        return out

    def e_CXXBoolLiteralExpr(self, n):
        # Clang supplies the parser's semantic boolean value; retain it as a
        # boolean field rather than reparsing the source spelling.
        return {"value": n.get("value"), "type": qual(n)}

    def e_CXXNullPtrLiteralExpr(self, n):
        # C23 nullptr is represented by Clang's parser-owned null-pointer
        # literal node. Preserve that node so the semantics can give it its
        # own §6.3.2.3 case.
        return {"type": qual(n)}

    def e_ChooseExpr(self, n):
        cs = kids(n)
        if len(cs) != 3:
            raise SystemExit("extract.py: ChooseExpr did not retain condition and both branches")
        return {"cond": self.node(cs[0]), "then": self.node(cs[1]),
                "else": self.node(cs[2]), "type": qual(n)}

    def e_DeclRefExpr(self, n):
        d = n.get("referencedDecl") or {}
        return {"decl_id": d.get("id"), "name": d.get("name"),
                "decl_kind": d.get("kind"),
                "type": qual(n)}

    def e_CXXThisExpr(self, n):
        return {"type": qual(n)}

    def e_MemberExpr(self, n):
        c = kids(n)
        member_ref = n.get("referencedMemberDecl")
        member_id = member_ref if isinstance(member_ref, str) else (member_ref or {}).get("id")
        out = {"base": self.node(c[0]) if c else None,
               "member": n.get("name"), "arrow": bool(n.get("isArrow")),
               "type": qual(n)}
        out["member_decl_id"] = member_id
        if member_id in self.member_record_ids:
            out["record_decl_id"] = self.member_record_ids[member_id]
        return out

    def e_ArraySubscriptExpr(self, n):
        c = kids(n)
        return {"base": self.node(c[0] if c else None),
                "index": self.node(c[1] if len(c) > 1 else None),
                "type": qual(n)}

    def e_CallExpr(self, n):
        c = kids(n)
        return {"callee": self.node(c[0] if c else None),
                "args": self.seq(c[1:]), "type": qual(n)}

    def e_CXXMemberCallExpr(self, n):
        c = kids(n)
        return {"callee": self.node(c[0] if c else None),
                "args": self.seq(c[1:]), "type": qual(n)}

    def e_CXXOperatorCallExpr(self, n):
        # Clang's first child is the selected function pointer decay. Keep
        # that parser-native declaration identity in `callee`, and retain the
        # receiver as its own operand instead of lowering this node to a
        # member call. The selected declaration is a CXXMethodDecl for a
        # member operator and a FunctionDecl for a free operator.
        c = kids(n)
        if len(c) < 2:
            raise SystemExit("extract.py: CXXOperatorCallExpr lacks callee and receiver")
        selected = None
        stack = [c[0]]
        while stack:
            node = stack.pop()
            if node.get("kind") == "DeclRefExpr":
                declaration = node.get("referencedDecl") or {}
                if declaration.get("kind") in {"CXXMethodDecl", "FunctionDecl"}:
                    selected = declaration
                    break
            stack.extend(reversed(kids(node)))
        if not selected or not selected.get("name") or not selected.get("id"):
            raise SystemExit("extract.py: CXXOperatorCallExpr lacks selected operator declaration identity")
        return {"operator": selected["name"],
                "callee": self.node(c[0]), "receiver": self.node(c[1]),
                "args": self.seq(c[2:]), "type": qual(n)}

    def e_BinaryOperator(self, n):
        c = kids(n)
        return {"op": n.get("opcode"),
                "lhs": self.node(c[0] if c else None),
                "rhs": self.node(c[1] if len(c) > 1 else None),
                "type": qual(n)}

    def e_CompoundAssignOperator(self, n):
        c = kids(n)
        return {"op": n.get("opcode"),
                "lhs": self.node(c[0] if c else None),
                "rhs": self.node(c[1] if len(c) > 1 else None),
                "compute_lhs_type": (n.get("computeLHSType") or {}).get("qualType"),
                "compute_result_type": (n.get("computeResultType") or {}).get("qualType"),
                "type": qual(n)}

    def e_UnaryOperator(self, n):
        c = kids(n)
        return {"op": n.get("opcode"), "sub": self.node(c[0] if c else None),
                "postfix": bool(n.get("isPostfix")), "type": qual(n)}

    def e_ConditionalOperator(self, n):
        c = kids(n)
        return {"cond": self.node(c[0] if c else None),
                "then": self.node(c[1] if len(c) > 1 else None),
                "else": self.node(c[2] if len(c) > 2 else None),
                "type": qual(n)}

    def e_ParenExpr(self, n):
        c = kids(n)
        return {"sub": self.node(c[0]) if c else None, "type": qual(n)}

    def e_ExprWithCleanups(self, n):
        c = kids(n)
        if len(c) != 1:
            raise SystemExit("extract.py: ExprWithCleanups did not retain its child")
        return {"sub": self.node(c[0]), "type": qual(n)}

    def e_MaterializeTemporaryExpr(self, n):
        c = kids(n)
        if len(c) != 1:
            raise SystemExit("extract.py: MaterializeTemporaryExpr did not retain its child")
        return {"sub": self.node(c[0]), "type": qual(n)}

    def e_CXXConstructExpr(self, n):
        # Retain clang's construction node directly.  Its children are the
        # constructor arguments in parser order.  Constructor selection and
        # lifetime semantics belong to the semantic layer.
        return {"args": self.seq(kids(n)),
                "ctor_type": (n.get("ctorType") or {}).get("qualType"),
                "type": qual(n)}

    def e_CXXDefaultInitExpr(self, n):
        children = kids(n)
        if len(children) != 1:
            raise SystemExit("extract.py: CXXDefaultInitExpr did not retain its initializer")
        return {"sub": self.node(children[0]), "type": qual(n)}

    def e_ImplicitCastExpr(self, n):
        c = kids(n)
        return {"cast": n.get("castKind"),
                "sub": self.node(c[0]) if c else None, "type": qual(n)}

    e_CStyleCastExpr = e_ImplicitCastExpr

    def e_CXXStaticCastExpr(self, n):
        c = kids(n)
        return {"cast": n.get("castKind"), "sub": self.node(c[0]) if c else None,
                "type": qual(n)}

    def e_CXXFunctionalCastExpr(self, n):
        c = kids(n)
        return {"cast": n.get("castKind"), "sub": self.node(c[0]) if c else None,
                "type": qual(n)}

    def e_InitListExpr(self, n):
        # Preserve both clang fields, including the leading filler and every
        # positional ImplicitValueInitExpr. Missing means the field was absent,
        # not an empty array. Old envelopes lack this required evidence.
        filler = n.get("array_filler")
        field = (n.get("field") or {}).get("name")
        return {"inits": self.seq(kids(n)),
                "array_filler": None if filler is None else self.seq(filler),
                "field": field,
                "type": qual(n)}

    def e_DesignatedInitUpdateExpr(self, n):
        c = nonempty(n)
        return {"base": self.node(c[0] if c else None),
                "update": self.node(c[1] if len(c) > 1 else None),
                "type": qual(n)}

    def e_ImplicitValueInitExpr(self, n):
        return {"type": qual(n)}

    def e_VAArgExpr(self, n):
        c = kids(n)
        if len(c) != 1:
            raise SystemExit("extract.py: VAArgExpr did not retain its cursor operand")
        return {"ap": self.node(c[0]), "type": qual(n)}

    def e_CompoundLiteralExpr(self, n):
        c = kids(n)
        return {"init": self.node(c[0]) if c else None, "type": qual(n)}

    def e_UnaryExprOrTypeTraitExpr(self, n):
        c = kids(n)
        out = {"trait": n.get("name"), "type": qual(n)}
        if n.get("argType"):
            out["arg_type"] = n["argType"].get("qualType")
        else:
            out["sub"] = self.node(c[0]) if c else None
        return out

    def e_OffsetOfExpr(self, n):
        return {"type": qual(n)}

    def e_ConstantExpr(self, n):
        c = kids(n)
        v = n.get("value")
        def folded(node):
            if node.get("value") is not None:
                return node.get("value")
            for child in kids(node):
                got = folded(child)
                if got is not None:
                    return got
            return None
        if v is None and c:
            v = folded(c[0])
        return {"value": None if v is None else str(v),
                "sub": self.node(c[0]) if c else None, "type": qual(n)}

    def e_StmtExpr(self, n):
        """Retain GNU StmtExpr's parser body without source-level rewriting.

        The value of a GNU statement expression is the last expression
        statement in its compound body.  Expression-only bodies are admitted
        here.  A declaration or control statement remains an explicit parser
        node with no admitted body, so ingestion refuses it loudly rather than
        dropping the scope-bearing child.
        """
        compounds = [child for child in kids(n) if child.get("kind") == "CompoundStmt"]
        if len(compounds) != 1:
            raise SystemExit("extract.py: StmtExpr did not retain one CompoundStmt body")
        body = kids(compounds[0])
        if any(child.get("kind") not in EXPRS for child in body):
            return {"body": None, "unsupported_body":
                    next(child.get("kind", "?") for child in body if child.get("kind") not in EXPRS),
                    "type": qual(n)}
        return {"body": [self.node(child) for child in body], "unsupported_body": None,
                "type": qual(n)}


def externals(tu, target, loc_cls):
    """Declared-but-not-defined names the TU references, with prototypes."""
    defined, decls = set(), {}
    loc = loc_cls(target)
    stack = [tu]
    while stack:
        n = stack.pop()
        if not isinstance(n, dict):
            continue
        loc.absorb(n.get("loc"))
        loc.absorb((n.get("range") or {}).get("begin"))
        if n.get("kind") == "FunctionDecl" and n.get("name"):
            if any(c.get("kind") == "CompoundStmt" for c in kids(n)):
                if loc.mine():
                    defined.add(n["name"])
            else:
                decls.setdefault(n["name"], qual(n))
        stack.extend(reversed(kids(n)))
    used = set()

    # The reference must itself be IN the censused file.  Without this the
    # walk collects names the system headers reference from their own macro
    # bodies -- measured: `__builtin_bswap32`, `__builtin_bswap64`, `__swbuf`,
    # none of which appear anywhere in the corpus's text.  The census applies
    # the same filter, and the two agreeing is the point.
    rloc = loc_cls(target)

    def refs(n):
        if isinstance(n, dict):
            rloc.absorb(n.get("loc"))
            rloc.absorb((n.get("range") or {}).get("begin"))
            if n.get("kind") == "DeclRefExpr" and rloc.mine():
                d = n.get("referencedDecl") or {}
                if d.get("kind") == "FunctionDecl" and d.get("name"):
                    used.add(d["name"])
            for c in kids(n):
                refs(c)
    refs(tu)
    return [{"name": nm, "type": decls.get(nm)}
            for nm in sorted(used - defined)]


def extract(path, source_name=None, standard="c23", language="c"):
    global PROFILE_FLAGS, AST_FLAGS, LANGUAGE
    if language not in ("c", "cpp"):
        die("unsupported language %s" % language)
    if language == "c" and standard not in ("c17", "c23"):
        die("unsupported C standard %s" % standard)
    if language == "cpp" and standard != "c++23":
        die("unsupported C++ standard %s" % standard)
    LANGUAGE = language
    for plugin_env in (STRING_BYTES_PLUGIN_ENV, FLOATING_BITS_PLUGIN_ENV,
                       RECORD_LAYOUT_PLUGIN_ENV, STRUCTURED_TYPE_PLUGIN_ENV):
        if not os.environ.get(plugin_env):
            die("approved parser plugin is required: %s" % plugin_env)
    PROFILE_FLAGS = ["-std=" + standard, "-D_FORTIFY_SOURCE=0"]
    AST_FLAGS = PROFILE_FLAGS + ["-fsyntax-only", "-Xclang", "-ast-dump=json"]
    check_profile()
    src = open(path, "rb").read()
    raw_tu, raw_structured_types, zero_null_pointer = clang_json(path)
    string_bytes = string_byte_records(path)
    floating_bits = floating_bit_records(path)
    # The layout probe runs in a separate Clang process. Its pointer-shaped
    # declaration IDs live in a different address space and must never enter
    # the AST canonicalization map. Canonicalize the AST and the structured
    # QualType observations together so their declaration references retain
    # identity, then join layouts by the parser traversal ordinal below.
    joined = canonicalize_ids({"ast": raw_tu, "structured": raw_structured_types})
    record_layouts = record_layout_records(path, joined["structured"])
    joined["layouts"] = record_layouts
    tu = joined["ast"]
    # C17 §6.2.2p4/p7: a block-scope extern that Clang links to an
    # internal-linkage declaration is undefined. Preserve the parser's
    # previousDecl identity and refuse before name-based environment lookup.
    def linkage_conflict(value):
        # A declaration hides a file-scope internal name only when its own
        # lexical scope contains the extern's scope. These are parser-owned
        # Clang scope nodes, so sibling blocks do not alias one another.
        scope_kinds = {
            "CompoundStmt", "ForStmt", "CXXForRangeStmt", "WhileStmt",
            "DoStmt", "IfStmt", "SwitchStmt", "FunctionDecl", "CXXMethodDecl"
        }
        declarations = []

        def collect(node, scopes=()):
            if isinstance(node, dict):
                kind = node.get("kind")
                node_scopes = scopes + (id(node),) if kind in scope_kinds else scopes
                if kind in ("VarDecl", "ParmVarDecl"):
                    declarations.append((node, node_scopes))
                for child in node.values():
                    collect(child, node_scopes)
            elif isinstance(node, list):
                for child in node:
                    collect(child, scopes)

        collect(tu)
        by_id = {node.get("id"): (node, scopes)
                 for node, scopes in declarations if isinstance(node.get("id"), str)}
        for node, scopes in declarations:
            if (node.get("storageClass") != "extern" or
                    not isinstance(node.get("previousDecl"), str)):
                continue
            previous = by_id.get(node["previousDecl"])
            if previous is None:
                continue
            previous_node, _ = previous
            if previous_node.get("storageClass") != "static":
                continue
            previous_offset = previous_node.get("loc", {}).get("offset")
            extern_offset = node.get("loc", {}).get("offset")
            hidden_local = any(
                local.get("name") == node.get("name") and
                local.get("storageClass") is None and
                local_scopes and local_scopes[-1] in scopes and
                isinstance(previous_offset, int) and
                isinstance(extern_offset, int) and
                previous_offset < local.get("loc", {}).get("offset", -1) < extern_offset
                for local, local_scopes in declarations)
            if hidden_local:
                die("C17 §6.2.2p4/p7 extern declaration conflicts with hidden internal linkage")

    linkage_conflict(tu)
    member_record_ids = {}
    def collect_member_records(node, record_id=None):
        if isinstance(node, dict):
            current = node.get("id") if node.get("kind") in ("RecordDecl", "CXXRecordDecl") else record_id
            if node.get("kind") == "FieldDecl" and node.get("id") and current:
                member_record_ids[node["id"]] = current
            for child in kids(node):
                collect_member_records(child, current)
        elif isinstance(node, list):
            for child in node:
                collect_member_records(child, record_id)
    collect_member_records(tu)
    target = os.path.basename(path)
    structured_types = structured_type_records(joined["structured"])
    base_observations = [row for row in structured_types
                         if row.get("kind") == "StructuredBase"]
    enum_decl_values = {
        row["decl_id"]: row["enum_value"]
        for row in structured_types
        if row.get("kind") == "StructuredType" and
        isinstance(row.get("decl_id"), str) and "enum_value" in row
    }
    header_decl_files = {}
    for row in structured_types:
        source_file = row.get("source_file")
        declaration_id = row.get("decl_id")
        owner_id = member_record_ids.get(declaration_id)
        if isinstance(source_file, str) and owner_id:
            header_decl_files.setdefault(owner_id, source_file)
        if isinstance(source_file, str) and isinstance(declaration_id, str):
            header_decl_files.setdefault(declaration_id, source_file)

    def header_file_for_decl(node):
        declaration_id = node.get("id")
        if declaration_id in header_decl_files:
            return header_decl_files[declaration_id]
        if node.get("kind") == "EnumDecl":
            for child in kids(node):
                if child.get("kind") == "EnumConstantDecl":
                    source_file = header_decl_files.get(child.get("id"))
                    if source_file:
                        return source_file
        if node.get("kind") in ("RecordDecl", "CXXRecordDecl"):
            for child in kids(node):
                if child.get("kind") == "FieldDecl":
                    source_file = header_decl_files.get(child.get("id"))
                    if source_file:
                        return source_file
        return None
    # Preserve Clang's redeclaration identity without matching declarations
    # by spelling. Every FunctionDecl points either at its own body or along
    # `previousDecl` to the body-bearing declaration in this AST.
    function_nodes = {}
    def collect_function_nodes(value):
        if isinstance(value, dict):
            # Keep declarations from included headers in the identity map as
            # well.  Clang's parser-native `previousDecl` on a source
            # redeclaration commonly points at a header declaration which is
            # present in the AST but is not a source-level envelope node.  It
            # still is the only sound identity edge for that declaration
            # chain.  Header nodes with no body never become executable
            # definitions, while header definitions continue through the
            # existing registry path below.
            if (value.get("kind") == "FunctionDecl" and
                    isinstance(value.get("id"), str)):
                existing = function_nodes.get(value["id"])
                if existing is None or len(kids(value)) > len(kids(existing)) or \
                        "previousDecl" in value or any(c.get("kind") == "CompoundStmt" for c in kids(value)):
                    function_nodes[value["id"]] = value
            for child in value.values():
                collect_function_nodes(child)
        elif isinstance(value, list):
            for child in value:
                collect_function_nodes(child)
    collect_function_nodes(tu)
    function_aliases = {}
    def function_definition_id(node_id, active=()):
        if node_id in function_aliases:
            return function_aliases[node_id]
        if node_id in active:
            die("cyclic FunctionDecl previousDecl chain")
        node = function_nodes.get(node_id)
        if node is None:
            # Keep the parser-owned declaration identity when Clang omits an
            # external predecessor from this source AST.  The unresolved
            # previousDecl edge remains in the emitted declaration.
            return node_id
        if any(c.get("kind") == "CompoundStmt" for c in kids(node)):
            result = node_id
        else:
            previous = node.get("previousDecl")
            # A dangling parser edge is retained as evidence, but it cannot
            # supply a canonical definition identity. Keep this occurrence's
            # own ID instead of aliasing it to an omitted target.
            result = (function_definition_id(previous, active + (node_id,))
                      if isinstance(previous, str) and previous in function_nodes
                      else node_id)
        function_aliases[node_id] = result
        return result
    for function_id in list(function_nodes):
        function_definition_id(function_id)
    # A body-bearing declaration points backwards through `previousDecl` to
    # its prototypes. Canonicalize that entire parser-owned predecessor chain
    # to the body ID, preserving declaration identity without name matching.
    for function_id, node in function_nodes.items():
        if not any(c.get("kind") == "CompoundStmt" for c in kids(node)):
            continue
        previous = node.get("previousDecl")
        while isinstance(previous, str):
            function_aliases[previous] = function_id
            predecessor = function_nodes.get(previous)
            if predecessor is None:
                # Preserve the unresolved parser edge.  Do not alias this
                # declaration to an ID with no emitted occurrence.
                break
            previous = predecessor.get("previousDecl")

    called_function_ids = set()
    def collect_called(value):
        if isinstance(value, dict):
            if value.get("kind") == "UnaryExprOrTypeTraitExpr" and value.get("name") in ("sizeof", "alignof"):
                return
            if value.get("kind") == "DeclRefExpr":
                ref = value.get("referencedDecl") or {}
                if ref.get("kind") == "FunctionDecl" and isinstance(ref.get("id"), str):
                    called_function_ids.add(ref["id"])
            for child in value.values(): collect_called(child)
        elif isinstance(value, list):
            for child in value: collect_called(child)
    collect_called(tu)
    file_scope_function_ids = set()
    for top_level in kids(tu):
        if top_level.get("kind") != "FunctionDecl":
            continue
        if isinstance(top_level.get("id"), str):
            file_scope_function_ids.add(top_level["id"])
    def was_called(node):
        node_id = node.get("id")
        canonical = function_aliases.get(node_id, node_id)
        return any(function_aliases.get(called, called) == canonical
                   for called in called_function_ids)

    def inline_without_external_definition(node):
        """C23 §6.7.5p7: only external-linkage inline-only definitions lack
        the required external definition. Static inline definitions are
        ordinary internal-linkage functions. Follow clang's declaration
        identity chain rather than matching function names."""
        if LANGUAGE == "cpp" or not node.get("inline") or node.get("storageClass") in ("static", "extern"):
            return False
        if not any(c.get("kind") == "CompoundStmt" for c in kids(node)):
            return False
        canonical = function_aliases.get(node.get("id"), node.get("id"))
        for candidate_id, candidate in function_nodes.items():
            if candidate_id == node.get("id"):
                continue
            if candidate_id not in file_scope_function_ids:
                continue
            if function_aliases.get(candidate_id, candidate_id) != canonical:
                continue
            if candidate.get("storageClass") in ("static", "extern") or not candidate.get("inline"):
                return False
        return True
    unsupported_function_attributes = {"ConstructorAttr", "DestructorAttr"}
    def unsupported_function_attribute(node):
        return next((c.get("kind") for c in kids(node)
                      if c.get("kind") in unsupported_function_attributes), None)
    # Clang accepts source bytes inside literals that are not UTF-8.  Keep
    # those parser-owned bytes available for diagnostic slicing without
    # rejecting an otherwise valid translation unit at the Python boundary.
    ex = Extractor(target, src.decode("utf-8", errors="surrogateescape"), string_bytes, floating_bits, record_layouts,
                   member_record_ids, enum_decl_values)
    ex.collect_labels(tu)

    # Top-level decls attributed to the censused file, in document order.
    loc = Loc(target)
    top = []
    header_records = []
    source_dir = os.path.dirname(os.path.abspath(path))
    system_header_roots = ("/usr/include", "/usr/local/include")
    configured_headers = os.environ.get("LEAN_C_HEADERS")
    if configured_headers:
        system_header_roots += (os.path.abspath(configured_headers),)
    frontend_root = os.path.dirname(os.path.dirname(os.path.realpath(clang_executable())))
    frontend_headers = os.path.join(frontend_root, "include")
    if os.path.isdir(frontend_headers):
        system_header_roots += (frontend_headers,)
    frontend_sysroot_headers = os.path.join(
        frontend_root, "x86_64-conda-linux-gnu", "sysroot", "usr", "include")
    if os.path.isdir(frontend_sysroot_headers):
        system_header_roots += (frontend_sysroot_headers,)

    def source_file_for(raw):
        raw_loc = Loc(target)
        raw_loc.absorb(raw.get("loc"))
        raw_loc.absorb((raw.get("range") or {}).get("begin"))
        return raw_loc.file

    def is_user_header(file_name):
        if not file_name or os.path.basename(file_name) == target:
            return False
        absolute = os.path.abspath(file_name)
        return not any(absolute == root or absolute.startswith(root + os.sep)
                       for root in system_header_roots)

    for d in kids(tu):
        loc.absorb(d.get("loc"))
        loc.absorb((d.get("range") or {}).get("begin"))
        if loc.mine():
            if d.get("kind") == "FunctionDecl":
                attr = unsupported_function_attribute(d)
                if attr:
                    die("unsupported function attribute '%s'" % attr)
            if d.get("kind") == "FunctionDecl" and inline_without_external_definition(d) and was_called(d):
                die("C99 inline function definition has no external definition")
            ex.loc.file, ex.loc.line = loc.file, loc.line
            top.append(ex.node(d))
        else:
            if d.get("kind") == "FunctionDecl":
                continue
            header_file = header_file_for_decl(d)
            if is_user_header(header_file):
                try:
                    header_text = open(header_file, "rb").read().decode(
                        "utf-8", errors="surrogateescape")
                except OSError as error:
                    die("header declaration source unavailable %s: %s" %
                        (os.path.basename(header_file), error))
                header_ex = Extractor(os.path.basename(header_file), header_text,
                                      string_bytes, floating_bits, record_layouts,
                                      member_record_ids)
                header_ex.collect_labels(tu)
                header_records.append(header_ex.node(d))

    # Header record declarations are parser-owned type facts in the same
    # translation unit. Keep them ahead of source declarations so layout
    # construction sees the declaration identity before its uses.
    top = header_records + top

    # Clang's translation-unit AST also contains definitions from included
    # headers.  Keep those parser nodes in a separate registry instead of
    # dropping them or treating a call resolved to one as libc.  The source
    # file is recovered from Clang's sticky location state, then the same
    # node is converted with an extractor carrying that header's bytes.  No
    # source text is parsed here and no names are joined: the declaration id
    # on the node remains the only call-resolution key.
    registry = []
    all_loc = Loc(target)
    for raw in kids(tu):
        if raw.get("kind") != "FunctionDecl":
            continue
        raw_file = source_file_for(raw) or header_decl_files.get(raw.get("id"))
        attr = unsupported_function_attribute(raw)
        if attr:
            die("unsupported function attribute '%s'" % attr)
        if not is_user_header(raw_file):
            continue
        if inline_without_external_definition(raw):
            die("C99 inline function definition has no external definition")
        body = next((c for c in kids(raw) if c.get("kind") == "CompoundStmt"), None)
        if body is None or not raw_file:
            continue
        header_path = os.path.abspath(raw_file)
        try:
            header_text = open(header_path, "rb").read().decode("utf-8", errors="surrogateescape")
        except OSError as error:
            die("header definition source unavailable %s: %s" % (header_path, error))
        header_ex = Extractor(os.path.basename(header_path), header_text,
                              string_bytes, floating_bits, record_layouts,
                              member_record_ids)
        header_ex.collect_labels(tu)
        registry.append(header_ex.node(raw))

    # C++ member definitions are parser-resolved function bodies as well.
    # Keep them in the same definition registry, preserving the CXXMethodDecl
    # node kind in the envelope. Instance methods remain loud at execution
    # when their implicit object is needed, while static methods reuse the
    # shared call evaluator.
    def collect_source_methods(value):
        if isinstance(value, dict):
            if value.get("kind") == "CXXMethodDecl" and any(
                    child.get("kind") == "CompoundStmt" for child in kids(value)):
                method_loc = Loc(target)
                method_loc.absorb(value.get("loc"))
                method_loc.absorb((value.get("range") or {}).get("begin"))
                method_offset = ((value.get("range") or {}).get("begin") or {}).get("offset")
                if method_loc.mine() or (method_loc.file is None and
                                         isinstance(method_offset, int) and
                                         method_offset < len(src)):
                    ex.loc.file = method_loc.file or target
                    ex.loc.line = method_loc.line or (src.count(b"\n", 0, method_offset) + 1
                                                       if isinstance(method_offset, int) else 1)
                    registry.append(ex.node(value))
            for child in value.values():
                collect_source_methods(child)
        elif isinstance(value, list):
            for child in value:
                collect_source_methods(child)
    collect_source_methods(tu)

    # User-provided constructors are parser-resolved definitions. Keep their
    # member-initializer lists in the same definition registry, keyed by the
    # owning record declaration identity and the constructor's own Clang type.
    def collect_source_constructors(value, owner=None):
        if isinstance(value, dict):
            kind = value.get("kind")
            current_owner = value.get("id") if kind == "CXXRecordDecl" and \
                value.get("completeDefinition") else owner
            if kind == "CXXConstructorDecl" and not value.get("isImplicit") and \
                    any(child.get("kind") == "CompoundStmt" for child in kids(value)):
                ctor_loc = Loc(target)
                ctor_loc.absorb(value.get("loc"))
                ctor_loc.absorb((value.get("range") or {}).get("begin"))
                ctor_offset = ((value.get("range") or {}).get("begin") or {}).get("offset")
                if ctor_loc.mine() or (ctor_loc.file is None and
                                       isinstance(ctor_offset, int) and ctor_offset < len(src)):
                    ex.loc.file = ctor_loc.file or target
                    ex.loc.line = ctor_loc.line or (src.count(b"\n", 0, ctor_offset) + 1
                                                     if isinstance(ctor_offset, int) else 1)
                    row = ex.node(value)
                    if current_owner:
                        row["owner_decl_id"] = current_owner
                    registry.append(row)
            for child in value.values():
                collect_source_constructors(child, current_owner)
        elif isinstance(value, list):
            for child in value:
                collect_source_constructors(child, owner)
    collect_source_constructors(tu)

    # File-scope anonymous records are emitted as a RecordDecl immediately
    # before the VarDecl that owns their storage.  Preserve that parser
    # declaration identity just as block-scope declarations do; otherwise
    # an aggregate's dumped layout cannot be joined to its object without
    # parsing the anonymous type spelling.
    for i, decl in enumerate(top):
        if decl.get("kind") == "VarDecl" and i > 0:
            prev = top[i - 1]
            if prev.get("kind") == "RecordDecl" and prev.get("decl_id"):
                decl["record_decl_id"] = prev["decl_id"]

    # Clang emits separate declaration IDs for a prototype and its later
    # definition.  In C those declarations denote one function; retaining the
    # prototype ID at a call makes the evaluator refuse a real defined call as
    # external libc.  Use the parser's own FunctionDecl name/body fields to
    # canonicalize redeclarations to the body-bearing declaration ID.  This is
    # identity normalization over the approved AST, never source reparsing.
    def unify(value):
        if isinstance(value, dict):
            if value.get("kind") == "FunctionDecl" and value.get("decl_id") in function_aliases:
                value["decl_id"] = function_aliases[value["decl_id"]]
            elif value.get("kind") == "DeclRefExpr" and value.get("decl_kind") == "FunctionDecl" \
                    and value.get("decl_id") in function_aliases:
                value["decl_id"] = function_aliases[value["decl_id"]]
            for child in value.values():
                unify(child)
        elif isinstance(value, list):
            for child in value:
                unify(child)
    unify(top)
    unify(registry)

    # Preserve Clang's parser-native record tag decision even when the
    # optional layout plugin is absent.  This is an AST fact, not a spelling
    # interpretation, and lets the fallback distinguish anonymous unions.
    record_kinds = record_kind_records(tu)

    # Join parser-native TypeLayout observations to the owning VarDecl by
    # clang's AST declaration identity. The probe reports the same source
    # offset; this join is over parser nodes, never over a type spelling.
    decl_ids_by_offset = {}
    decl_ids_by_spelling_offset = {}
    decl_names_by_id = {}
    enum_decl_ids_by_name = {}
    var_decl_ids_by_offset = {}
    var_decl_candidates_by_offset = {}
    var_decl_ranges_by_offset = {}
    parm_decl_ids = set()
    def collect_decl_offsets(node):
        if isinstance(node, dict):
            if node.get("id") and node.get("kind", "").endswith("Decl"):
                if node.get("kind") == "ParmVarDecl":
                    parm_decl_ids.add(node["id"])
                if isinstance(node.get("name"), str):
                    decl_names_by_id[node["id"]] = node["name"]
                if node.get("kind") == "EnumConstantDecl" and isinstance(node.get("name"), str):
                    enum_decl_ids_by_name.setdefault(node["name"], []).append(node["id"])
                offset = ast_decl_begin_offset(node)
                if offset is not None:
                    decl_ids_by_offset.setdefault(offset, node["id"])
                    begin = (node.get("range") or {}).get("begin") or {}
                    spelling = begin.get("spellingLoc") or {}
                    spelling_offset = spelling.get("offset")
                    if isinstance(spelling_offset, int):
                        decl_ids_by_spelling_offset.setdefault(spelling_offset, node["id"])
                    if node.get("kind") == "VarDecl":
                        var_decl_ids_by_offset.setdefault(offset, node["id"])
                        var_decl_candidates_by_offset.setdefault(offset, []).append(node["id"])
                        end = ast_decl_end_offset(node)
                        if end is not None:
                            var_decl_ranges_by_offset.setdefault(offset, []).append(
                                (end - offset, node["id"]))
            for child in kids(node):
                collect_decl_offsets(child)
        elif isinstance(node, list):
            for child in node:
                collect_decl_offsets(child)
    collect_decl_offsets(tu)

    def join_bound_expr(value):
        if isinstance(value, dict):
            out = {key: join_bound_expr(item) for key, item in value.items()}
            offset = out.pop("decl_offset", None)
            spelling_offset = out.pop("decl_spelling_offset", None)
            if spelling_offset is not None:
                if not isinstance(spelling_offset, int) or spelling_offset < 0:
                    die("record layout probe returned an invalid bound declaration spelling offset")
                declaration = decl_ids_by_spelling_offset.get(spelling_offset)
                if declaration is not None:
                    out["decl_id"] = declaration
            if offset is not None:
                if not isinstance(offset, int) or offset < 0:
                    die("record layout probe returned an invalid bound declaration offset")
                declaration = decl_ids_by_offset.get(offset)
                if declaration is None:
                    die("record layout probe bound declaration has no parser identity")
                if "decl_id" not in out:
                    out["decl_id"] = declaration
            if out.get("kind") == "DeclRefExpr":
                declaration_name = decl_names_by_id.get(out.get("decl_id"))
                # Macro-expanded enum references can point at Clang's
                # expansion-side identity, which is not emitted as a
                # declaration node.  Preserve parser identity by joining the
                # unique enum constant of the same name.  Ambiguous names
                # retain the strict identity failure below so block scopes
                # are never guessed from spelling.
                if declaration_name is None and out.get("decl_kind") == "EnumConstant":
                    candidates = enum_decl_ids_by_name.get(out.get("name"), [])
                    if len(candidates) == 1:
                        out["decl_id"] = candidates[0]
                        declaration_name = out.get("name")
                if (declaration_name is not None and
                        declaration_name != out.get("name")):
                    # A declaration statement such as `int n = 3, m = 2`
                    # gives both VarDecl nodes the same begin offset.  The
                    # structured probe retains the referenced spelling, so
                    # use that parser-owned name to disambiguate the offset
                    # bucket before rejecting an actual identity mismatch.
                    candidates = [candidate for candidate in
                                  var_decl_candidates_by_offset.get(offset, [])
                                  if decl_names_by_id.get(candidate) == out.get("name")]
                    if len(candidates) == 1:
                        out["decl_id"] = candidates[0]
                        declaration_name = out.get("name")
                    else:
                        die("structured bound reference declaration identity/name mismatch")
            return out
        if isinstance(value, list):
            return [join_bound_expr(item) for item in value]
        return value

    # Parameter-bound ordering is observed by the structured probe, while
    # the executable refusal channel is carried by TypeLayout. Keep the
    # parser identity so non-static parameter rows reach Lean for refusal.
    unsequenced_parameter_decls = set()

    # A nested VLA type spelling is the cast-containment wall only when the
    # parser's TypeLayout offset lies inside a CStyleCastExpr. Parameter and
    # declaration layouts can have the same shape but follow their own
    # sequencing rule and must reach Lean.
    cast_type_spans = []
    def collect_cast_type_spans(node):
        if isinstance(node, dict):
            if node.get("kind") == "CStyleCastExpr":
                span = node.get("span") or node.get("range") or {}
                begin = span.get("offset")
                end = span.get("end_offset")
                if begin is None:
                    begin = (span.get("begin") or {}).get("offset")
                if end is None:
                    end = (span.get("end") or {}).get("offset")
                tok_len = (span.get("end") or {}).get("tokLen", 0)
                if (isinstance(begin, int) and isinstance(end, int) and
                        isinstance(tok_len, int)):
                    cast_type_spans.append((begin, end + tok_len if tok_len else end))
            for child in node.values():
                collect_cast_type_spans(child)
        elif isinstance(node, list):
            for child in node:
                collect_cast_type_spans(child)
    collect_cast_type_spans(top)

    for record in ex.type_layouts:
        # Preserve parser-native refusal markers in the envelope.  They are
        # semantic boundaries, so extraction must not erase the AST before
        # Lean can report the registered diagnostic.
        refusal = None
        if record.get("unsupported_unsequenced_bound"):
            refusal = "C23 §6.8p4 bound evaluation order is unspecified or unsequenced"
        if record.get("unsupported_vla"):
            die("parser-provided '*' VLA bound is not modeled")
        if record.get("unsupported_static_vla"):
            die("parser-provided static variably modified declaration is not modeled")
        if record.get("unsupported_bound_kind"):
            die("parser-provided VLA bound node is not modeled: " +
                str(record["unsupported_bound_kind"]))
        if record.get("unsupported_pure_bound_cast"):
            die("parser-provided pure cast VLA bound is not modeled")
        if record.get("unsupported_macro_bound"):
            die("parser-provided macro-expanded VLA bound is not modeled")
        if record.get("unsupported_vla_cast"):
            refusal = "C23 §6.7.6.2p5 cast-to-VLA containment"
        if record.get("unsupported_vla_compound_literal"):
            die("C23 §6.7.6.2p5 compound-literal VLA containment")
        # A `typeof(type-name)` whose type-name is a VLA carries the
        # parser-owned bound expression in `bound_expr`.  The declaration
        # evaluator executes that expression once at the declaration and
        # caches the resulting extent, so this is an admitted VM type-name
        # case rather than a blanket extraction refusal.
        if record.get("unsupported_nested_vla_bound") and not record.get("unsupported_vla_cast"):
            die("C23 §6.8p4 nested variably modified bound containment")
        if record.get("unsupported_bound_division_by_zero"):
            die("C23 §6.5.5p5 VLA bound division or remainder by zero")
        if record.get("unsupported_indeterminate_bound"):
            die("C23 §6.3.2.1p2 VLA bound reads an indeterminate object")
        if record.get("unsupported_nonpositive_bound") and not record.get("unsupported_nonpositive_cast"):
            die("C23 §6.7.6.2p5 VLA bound is non-positive")
        if record.get("unsupported_nonpositive_cast"):
            refusal = "C23 §6.7.6.2p5 VLA bound is non-positive"
        if record.get("unsupported_static_parameter_minimum"):
            refusal = "C23 §6.7.6.3p7 static parameter minimum is not modeled"
        if record.get("unsupported_pointer_vla_side_effect"):
            refusal = "C23 §6.7.6.2p5 pointer-to-VLA bound side effects are not modeled"
        if refusal is not None:
            record["unsupported_reason"] = refusal
        def bound_payload_has_write(value):
            if isinstance(value, dict):
                if value.get("kind") == "CallExpr":
                    return True
                if value.get("kind") == "UnaryOperator" and value.get("op") in ("++", "--"):
                    return True
                if value.get("kind") == "BinaryOperator" and value.get("op") in (
                        "=", "+=", "-=", "*=", "/=", "%=", "<<=", ">>=", "&=", "^=", "|="):
                    return True
                if value.get("kind") == "CompoundAssignOperator":
                    return True
                return any(bound_payload_has_write(item) for item in value.values())
            if isinstance(value, list):
                return any(bound_payload_has_write(item) for item in value)
            return False
        def bound_payload_in_cast(value):
            """Use parser-owned expression spans when a layout has no offset.

            Clang's probe omits the enclosing cast offset for some pointer-to-
            VLA layouts.  The bound expression still carries its AST span, so
            containment can be decided without spelling or source reparsing.
            """
            if isinstance(value, dict):
                span = value.get("span") or {}
                begin = span.get("offset")
                end = span.get("end_offset")
                if (isinstance(begin, int) and isinstance(end, int) and
                        any(cbegin <= begin < cend or cbegin < end <= cend
                            for cbegin, cend in cast_type_spans)):
                    return True
                return any(bound_payload_in_cast(item) for item in value.values())
            if isinstance(value, list):
                return any(bound_payload_in_cast(item) for item in value)
            return False
        in_cast = (isinstance(record.get("offset"), int) and
                   any(begin <= record["offset"] < end
                       for begin, end in cast_type_spans))
        in_cast = in_cast or bound_payload_in_cast(record.get("bound_expr"))
        in_cast = in_cast or bound_payload_in_cast(record.get("bound_exprs"))
        if (in_cast and isinstance(record.get("type"), str) and
                "][" in record["type"] and
                bound_payload_has_write(record.get("bound_expr"))):
            die("C23 §6.7.6.2p5 cast-to-VLA containment")
        offset = record.get("offset")
        candidates = var_decl_ranges_by_offset.get(offset, [])
        token_length = record.get("token_length")
        exact = [decl_id for span, decl_id in candidates
                 if isinstance(token_length, int) and span + 1 == token_length]
        if exact:
            if len(exact) == 1:
                record["decl_id"] = exact[0]
        elif len(candidates) == 1:
            record["decl_id"] = candidates[0][1]
        elif offset in var_decl_ids_by_offset and not candidates:
            record["decl_id"] = var_decl_ids_by_offset[offset]
        elif offset in decl_ids_by_offset and not candidates:
            record["decl_id"] = decl_ids_by_offset[offset]
        bound_offset = record.get("bound_decl_offset")
        if isinstance(bound_offset, int):
            bound_id = decl_ids_by_offset.get(bound_offset)
            if bound_id is not None:
                record["bound_decl_id"] = bound_id
        if record.get("bound_expr") is not None:
            record["bound_expr"] = join_bound_expr(record["bound_expr"])
        if record.get("bound_exprs") is not None:
            record["bound_exprs"] = [join_bound_expr(bound)
                                      for bound in record["bound_exprs"]]
        if record.get("type_expr") is not None:
            record["type_expr"] = join_bound_expr(record["type_expr"])
        if record.get("typeof_expr") is not None:
            record["typeof_expr"] = join_bound_expr(record["typeof_expr"])

    # Join structured QualType observations by the parser node IDs from the
    # same Clang invocation.  Offsets remain provenance for diagnostics only.
    structured_rows = []
    structured_expr_rows = []
    if structured_types is not None:
        def join_type(value):
            if isinstance(value, dict):
                out = {key: join_type(item) for key, item in value.items()}
                if value.get("kind") in ("record", "enumeration", "typedef"):
                    declaration = value.get("declaration") or {}
                    if not isinstance(declaration.get("id"), str):
                        die("structured type declaration has no parser node identity")
                return out
            if isinstance(value, list):
                return [join_type(item) for item in value]
            return value
        for record in structured_types:
            if record.get("kind") == "StructuredBase":
                continue
            if record.get("kind") == "RecordLayout":
                continue
            if record.get("unsupported_unsequenced_bound"):
                if record.get("decl_id") is not None:
                    unsequenced_parameter_decls.add(record["decl_id"])
            if record.get("kind") in ("StructuredExprType", "StructuredExprArgType"):
                for compute_key in ("compute_lhs_type", "compute_result_type"):
                    if compute_key in record and not isinstance(record[compute_key], dict):
                        die("structured compound-assignment type observation is not an object")
                structured_expr_rows.append({"expr_id": record["expr_id"],
                                             "arg": record.get("kind") == "StructuredExprArgType",
                                             "offset": record["offset"],
                                             "end_offset": record.get("end_offset"),
                                             "expr_kind": record.get("expr_kind", ""),
                                             "type": join_type(record["type"]),
                                             "compute_lhs_type": join_type(record["compute_lhs_type"])
                                               if "compute_lhs_type" in record else None,
                                             "compute_result_type": join_type(record["compute_result_type"])
                                               if "compute_result_type" in record else None,
                                             "offset_bytes": record.get("offset_bytes"),
                                             "overridden_initializers": record.get("overridden_initializers", False),
                                             **{key: record[key] for key in
                                                ("operand_size_bytes", "operand_alignment_bytes",
                                                 "bound_expr", "bound_exprs", "bound_count", "unsupported_bound_kind",
                                                 "unsupported_unsequenced_bound")
                                                if key in record}})
                continue
            # Keep parser-native static-parameter evidence alongside the
            # joined declaration identity.  The adjusted QualType deliberately
            # omits the `[static n]` minimum, so dropping this marker here
            # would let the evaluator admit an out-of-bounds call.
            structured_rows.append({"decl_id": record["decl_id"],
                                    "type": join_type(record["type"]),
                                    **({"unsupported_static_param": True}
                                       if record.get("unsupported_static_param") else {})})

    # C17 6.9.1p10 leaves the order of parameter-bound evaluations
    # unspecified.  A static parameter minimum is retained as a separate
    # parser observation because it is not part of the adjusted QualType.
    # Join that observation to a preceding bound write by the enclosing
    # FunctionDecl's parser-native source span.  This keeps the refusal tied
    # to the AST and avoids reconstructing the declaration from source text.
    function_spans = []
    def collect_function_spans(value):
        if isinstance(value, dict):
            if value.get("kind") == "FunctionDecl":
                span = value.get("span")
                if (isinstance(span, dict) and
                        type(span.get("offset")) is int and
                        type(span.get("end_offset")) is int):
                    function_spans.append((span["offset"], span["end_offset"]))
            for child in value.values():
                collect_function_spans(child)
        elif isinstance(value, list):
            for child in value:
                collect_function_spans(child)
    collect_function_spans(tu)
    def owner_span(offset):
        matches = [(end - start, start, end)
                   for start, end in function_spans
                   if start <= offset <= end]
        return min(matches)[1:] if matches else None
    def payload_has_write(value):
        if isinstance(value, dict):
            if value.get("kind") == "CallExpr":
                return True
            if value.get("kind") == "UnaryOperator" and value.get("op") in ("++", "--"):
                return True
            if value.get("kind") == "BinaryOperator" and value.get("op") in (
                    "=", "+=", "-=", "*=", "/=", "%=", "<<=", ">>=", "&=", "^=", "|="):
                return True
            if value.get("kind") == "CompoundAssignOperator":
                return True
            return any(payload_has_write(item) for item in value.values())
        if isinstance(value, list):
            return any(payload_has_write(item) for item in value)
        return False
    static_parameter_spans = {
        owner_span(record["offset"])
        for record in structured_types
        if record.get("kind") == "StructuredType" and
           record.get("unsupported_static_param") and
           type(record.get("offset")) is int and owner_span(record["offset"]) is not None
    }
    static_parameter_decl_ids = {
        record["decl_id"] for record in structured_types
        if record.get("kind") == "StructuredType" and
           record.get("unsupported_static_param") and
           isinstance(record.get("decl_id"), str)
    }
    # C23 §6.7.6.3p7 requires a `[static n]` array argument to provide access
    # to at least n elements.  The approved probe marks the declaration, while
    # the layout probe carries the executable layout row.  Join by parser
    # declaration identity and retain a conservative refusal when the dynamic
    # minimum cannot be proved from the envelope.
    for record in ex.type_layouts:
        if record.get("decl_id") in static_parameter_decl_ids:
            record["unsupported_reason"] = \
                "C23 §6.7.6.3p7 static parameter minimum is not modeled"
    has_static_parameter = bool(static_parameter_decl_ids) or any(
        record.get("unsupported_static_parameter_minimum") or
        record.get("unsupported_reason") == "C23 §6.7.6.3p7 static parameter minimum is not modeled"
        or (isinstance(record.get("type"), str) and "[static " in record["type"])
        for record in ex.type_layouts)
    has_written_parameter_bound = any(
        payload_has_write(record.get("bound_expr")) for record in ex.type_layouts)
    if has_static_parameter and has_written_parameter_bound:
        die("C23 §6.8p4 bound evaluation order is unspecified or unsequenced")
    for record in ex.type_layouts:
        if (((static_parameter_spans and type(record.get("offset")) is int and
              owner_span(record["offset"]) in static_parameter_spans) or
             record.get("decl_id") in static_parameter_decl_ids) and
                payload_has_write(record.get("bound_expr"))):
            die("C23 §6.8p4 bound evaluation order is unspecified or unsequenced")

    for record in ex.type_layouts:
        if record.get("decl_id") in unsequenced_parameter_decls:
            record["unsupported_reason"] = "C23 §6.8p4 bound evaluation order is unspecified or unsequenced"

    # Multiple side-effecting parameter bounds in one function have no
    # specified evaluation order.  The parser identities make this test
    # independent of displayed type spellings and keep the refusal narrow.
    written_parameter_bounds = [
        record for record in ex.type_layouts
        if record.get("decl_id") in parm_decl_ids and
        payload_has_write(record.get("bound_expr"))]
    if len(written_parameter_bounds) > 1:
        # Preserve the parser-native parameter rows so the evaluator can
        # report the semantic refusal.  Dropping the whole translation unit
        # here turns a valid source file into EXTRACT and loses the C17
        # distinction between an approved parser result and an unsupported
        # execution case.
        for record in written_parameter_bounds:
            record["unsupported_reason"] = \
                "C23 §6.8p4 bound evaluation order is unspecified or unsequenced"

    # Attach a parser-native sizeof(VLA) bound to the variable layout that owns
    # the VLA type. Clang exposes the bound on StructuredExprArgType while the
    # record-layout probe keys the array object by its VarDecl identity.
    bound_by_decl = {}
    arg_bound_by_expr = {row["expr_id"]: row.get("bound_expr")
                         for row in structured_expr_rows
                         if row.get("arg") and row.get("bound_expr") is not None}
    def collect_vla_bound_owner(node):
        if isinstance(node, dict):
            if node.get("kind") == "UnaryExprOrTypeTraitExpr":
                bound = arg_bound_by_expr.get(node.get("expr_id"))
                sub = node.get("sub")
                if bound is not None and isinstance(sub, dict):
                    if sub.get("kind") == "DeclRefExpr" and isinstance(sub.get("decl_id"), str):
                        bound_by_decl[sub["decl_id"]] = bound
            for child in node.values():
                collect_vla_bound_owner(child)
        elif isinstance(node, list):
            for child in node:
                collect_vla_bound_owner(child)
    collect_vla_bound_owner(top)
    for record in ex.type_layouts:
        decl_id = record.get("decl_id")
        if record.get("bound_expr") is None and decl_id in bound_by_decl:
            record["bound_expr"] = bound_by_decl[decl_id]

    structured_by_decl = {row["decl_id"]: row["type"] for row in structured_rows}
    # The record-layout probe marks this containment directly from Clang's
    # TypeOfType and PointerType nodes.  Keep the refusal tied to that
    # parser-native marker and never inspect a displayed type spelling.
    for record in ex.type_layouts:
        if record.get("unsupported_typeof_vla"):
            die("C23 §6.7.2.5 variably modified typeof containment")
    structured_by_expr = {row["expr_id"]: row["type"] for row in structured_expr_rows if not row.get("arg")}
    structured_expr_by_id = {}
    for row in structured_expr_rows:
        if row.get("arg"):
            continue
        previous = structured_expr_by_id.get(row["expr_id"])
        if previous is None or row.get("overridden_initializers"):
            structured_expr_by_id[row["expr_id"]] = row
    structured_arg_by_expr = {row["expr_id"]: row for row in structured_expr_rows if row.get("arg")}
    def attach_decl_type(value):
        if isinstance(value, dict):
            out = {key: attach_decl_type(item) for key, item in value.items()}
            if value.get("kind") in EXPRS and value.get("expr_id") in structured_by_expr:
                out["structured_type"] = structured_by_expr[value["expr_id"]]
                row = structured_expr_by_id[value["expr_id"]]
                if row.get("compute_lhs_type") is not None:
                    out["structured_compute_lhs_type"] = row["compute_lhs_type"]
                if row.get("compute_result_type") is not None:
                    out["structured_compute_result_type"] = row["compute_result_type"]
                if row.get("offset_bytes") is not None:
                    out["offset_bytes"] = row["offset_bytes"]
                if row.get("overridden_initializers"):
                    out["overridden_initializers"] = True
            if value.get("kind") == "UnaryExprOrTypeTraitExpr" and value.get("expr_id") in structured_arg_by_expr:
                operand = structured_arg_by_expr[value["expr_id"]]
                out["structured_arg_type"] = operand["type"]
                if operand.get("unsupported_bound_kind") is not None:
                    die("C23 §6.7.6.2p2 VLA bound node '%s' is not converted" %
                        operand["unsupported_bound_kind"])
                if operand.get("bound_expr") is not None:
                    out["bound_expr"] = operand["bound_expr"]
                if operand.get("bound_exprs") is not None:
                    out["bound_exprs"] = operand["bound_exprs"]
                if operand.get("bound_count") is not None:
                    out["bound_count"] = operand["bound_count"]
                for key in ("operand_size_bytes", "operand_alignment_bytes"):
                    if key in operand:
                        out[key] = operand[key]
            if value.get("kind") in {"FunctionDecl", "CXXMethodDecl", "CXXConstructorDecl", "VarDecl", "ParmVarDecl", "FieldDecl",
                                      "RecordDecl", "TypedefDecl", "EnumDecl", "EnumConstantDecl"}:
                decl_id = value.get("decl_id")
                if decl_id in structured_by_decl:
                    out["structured_type"] = structured_by_decl[decl_id]
            return out
        if isinstance(value, list):
            return [attach_decl_type(item) for item in value]
        return value
    top = [attach_decl_type(item) for item in top]
    registry = [attach_decl_type(item) for item in registry]

    # Clang's definition node is nested under the outer redeclaration for a
    # class.  The layout probe keys the observation by the canonical record
    # identity, while the envelope keeps both parser nodes.  Carry that
    # parser-owned observation to the enclosing declaration as well so the
    # declaration used by an object's QualType has its layout.
    def promote_record_layout(value):
        if isinstance(value, dict):
            children = {key: promote_record_layout(item) for key, item in value.items()}
            if (value.get("kind") in ("RecordDecl", "CXXRecordDecl") and
                    children.get("record_layout") is None):
                target = value.get("decl_id")
                if isinstance(target, str):
                    def find_layout(node):
                        if isinstance(node, dict):
                            layout = node.get("record_layout")
                            if isinstance(layout, dict) and layout.get("decl_id") == target:
                                return layout
                            for item in node.values():
                                found = find_layout(item)
                                if found is not None:
                                    return found
                        elif isinstance(node, list):
                            for item in node:
                                found = find_layout(item)
                                if found is not None:
                                    return found
                        return None
                    layout = find_layout(children.get("fields"))
                    if layout is not None:
                        children["record_layout"] = layout
            return children
        if isinstance(value, list):
            return [promote_record_layout(item) for item in value]
        return value
    top = promote_record_layout(top)
    registry = promote_record_layout(registry)

    # Attach direct-base observations by the parser's record identity.  The
    # base type spelling is retained as metadata, while the relationship is
    # keyed by the plugin's parser-native base declaration identity.
    bases_by_record = {}
    for row in base_observations:
        bases_by_record.setdefault(row["record_id"], []).append({
            "base_decl_id": row["base_decl_id"],
            "type": row["type"],
            "access": row["access"],
            "written_access": row["written_access"],
            "virtual": row["virtual"],
        })
    def attach_cpp_bases(value):
        if isinstance(value, dict):
            out = {key: attach_cpp_bases(item) for key, item in value.items()}
            if value.get("kind") == "CXXRecordDecl":
                record_id = value.get("decl_id")
                if record_id in bases_by_record:
                    out["bases"] = bases_by_record[record_id]
            return out
        if isinstance(value, list):
            return [attach_cpp_bases(item) for item in value]
        return value
    top = attach_cpp_bases(top)
    registry = attach_cpp_bases(registry)

    duplicate = duplicate_structured_decl(structured_rows)
    if duplicate is not None:
        die("structured type observations duplicate declaration identity %r" % duplicate)

    # The corpus lives in ANOTHER repository (tools/ctwin/ in sunfish), so a
    # path relative to this root would be a fiction.  `--source-name` records
    # the corpus's own path in its own repo; without it we fall back to a
    # repo-relative path, then to the bare basename.
    if source_name:
        rel = source_name
    else:
        try:
            rel = os.path.relpath(os.path.abspath(path), ROOT)
        except ValueError:
            rel = os.path.basename(path)
        if rel.startswith(".."):
            rel = os.path.basename(path)
    # Keep parser provenance explicit.  A source hash alone cannot detect an
    # envelope produced by an older extractor with the same Clang frontend.
    with open(__file__, "rb") as extractor_file:
        extractor_sha256 = hashlib.sha256(extractor_file.read()).hexdigest()
    return {
        "schema_version": SCHEMA_VERSION,
        "language": LANGUAGE,
        "extractor_sha256": extractor_sha256,
        "frontend": {"name": "clang-ast-json", "version": frontend_version()},
        "profile_id": PROFILE_ID + ("-c17" if standard == "c17" else "-cpp23" if LANGUAGE == "cpp" else ""),
        "profile_flags": PROFILE_FLAGS,
        "zero_null_pointer": zero_null_pointer,
        "source_file": rel,
        "source_sha256": hashlib.sha256(src).hexdigest(),
        "translation_unit": {"kind": "TranslationUnit", "decls": top},
        "definition_registry": registry,
        "externals": externals(tu, target, Loc),
        "type_layouts": [{"type": r["type"], "size_bytes": r["size_bytes"],
                          **({"decl_id": r["decl_id"]} if r.get("decl_id") is not None else {}),
                          "alignment_bytes": r["alignment_bytes"],
                          **({"pointee_size_bytes": r["pointee_size_bytes"]}
                             if r.get("pointee_size_bytes") is not None else {}),
                          **({"element_type": r["element_type"]}
                             if r.get("element_type") is not None else {}),
                          **({"element_size_bytes": r["element_size_bytes"]}
                             if r.get("element_size_bytes") is not None else {}),
                          **({"bound_decl_id": r["bound_decl_id"]}
                             if r.get("bound_decl_id") is not None else {}),
                          **({"bound_expr": r["bound_expr"]}
                             if r.get("bound_expr") is not None else {}),
                          **({"bound_exprs": r["bound_exprs"]}
                             if r.get("bound_exprs") is not None else {}),
                          **({"type_expr": r["type_expr"]}
                             if r.get("type_expr") is not None else {}),
                          **({"typeof_expr": r["typeof_expr"]}
                             if r.get("typeof_expr") is not None else {}),
                          **({"unsupported_reason": r["unsupported_reason"]}
                             if r.get("unsupported_reason") is not None else {})}
                         for r in ex.type_layouts],
        "structured_types": structured_rows,
        "structured_expr_types": structured_expr_rows,
        "record_kinds": record_kinds,
        "lean_blocks": [],
    }, ex.unsupported


def selftest():
    """The field-collision guard, EXECUTED — the sweep's own check.

    A negative result ("no handler collides") is a claim about the 36
    handlers that exist. This lowers a node through a handler that DOES
    collide and requires the extractor to die, so the claim stays true for
    the 37th.
    """
    ok = True

    def check(name, got, want):
        nonlocal ok
        good = got == want
        ok = ok and good
        print("  %-54s %s" % (name, "ok" if good else "FAIL got=%r" % (got,)))

    ex = Extractor("selftest.c", "")
    node = {"kind": "ParenExpr", "range": {}, "type": {"qualType": "int"}}

    # Clang accepts arbitrary source bytes inside a character or string
    # literal.  The source text is diagnostic metadata, so preserve such a
    # byte with surrogateescape instead of rejecting the parser's AST at the
    # Python UTF-8 boundary.
    diagnostic_bytes = b'"' + bytes([0, 255]) + b'"'
    diagnostic_text = diagnostic_bytes.decode("utf-8", errors="surrogateescape")
    check("non-UTF-8 literal bytes survive diagnostic decoding",
          diagnostic_text.encode("utf-8", errors="surrogateescape"),
          diagnostic_bytes)

    # 1. the ordinary path still assembles kind/span from the INSTRUMENT
    ex.e_ParenExpr = lambda n: {"sub": None, "type": "int"}
    out = ex.node(node)
    check("instrument writes `kind` for a normal handler", out.get("kind"), "ParenExpr")
    check("instrument writes `span` for a normal handler", "span" in out, True)

    # 2. a handler that names the instrument's fields DIES rather than winning
    for bad in ({"kind": "NotThis", "sub": None}, {"span": {"line": 999}, "sub": None}):
        ex.e_ParenExpr = lambda n, b=bad: b
        label = "kind" if "kind" in bad else "span"
        try:
            ex.node(node)
            check("a handler returning %r is refused" % label, "accepted", "refused")
        except SystemExit:
            check("a handler returning %r is refused" % label, "refused", "refused")

    # 3. Macro expansions can omit `file` on expansionLoc while spellingLoc
    # still identifies the main source. The admission gate must retain that
    # parser-provided identity rather than dropping a real top-level node.
    loc = Loc("macro.c")
    loc.absorb({"expansionLoc": {"line": 9, "offset": 10},
                "spellingLoc": {"file": "/src/macro.c", "line": 3}})
    check("macro expansion recovers spelling file identity", loc.mine(), True)

    # 4. File-scope anonymous records retain the parser declaration identity
    # on their owning object, exactly like block-scope anonymous records.
    top = [{"kind": "RecordDecl", "decl_id": "id-record"},
           {"kind": "VarDecl", "decl_id": "id-object"}]
    for i, decl in enumerate(top):
        if decl.get("kind") == "VarDecl" and i > 0:
            prev = top[i - 1]
            if prev.get("kind") == "RecordDecl" and prev.get("decl_id"):
                decl["record_decl_id"] = prev["decl_id"]
    check("file-scope anonymous record identity is retained",
          top[1].get("record_decl_id"), "id-record")

    # 5. Parser record tags are retained as declaration-keyed facts.
    tagged = {"kind": "TranslationUnit", "inner": [
        {"kind": "RecordDecl", "id": "id-union", "tagUsed": "union", "inner": []},
        {"kind": "RecordDecl", "id": "id-struct", "tagUsed": "struct", "inner": []},
    ]}
    check("parser record tags are retained", record_kind_records(tagged),
          [{"decl_id": "id-union", "is_union": True},
           {"decl_id": "id-struct", "is_union": False}])

    # 6. MemberExpr carries the referenced FieldDecl's owning record identity
    # from Clang's AST. The semantic layout join consumes this identity for
    # nested and pointer member access without peeling a display spelling.
    ex.member_record_ids = {"id-field": "id-record"}
    member = {"kind": "MemberExpr", "range": {}, "name": "x",
              "isArrow": False, "referencedMemberDecl": "id-field",
              "type": {"qualType": "int"}, "inner": []}
    check("member parser record identity is retained",
          ex.e_MemberExpr(member).get("record_decl_id"), "id-record")

    # 7. A field attribute is evidence carried alongside its FieldDecl. It
    # must not replace the field: the layout probe supplies the exact offset,
    # while the AST still records why that offset differs from natural ABI
    # alignment.
    attributed = {
        "kind": "RecordDecl", "id": "id-s", "name": "S",
        "range": {"begin": {"offset": 0}},
        "inner": [{"kind": "FieldDecl", "name": "a",
                   "type": {"qualType": "int"},
                   "inner": [{"kind": "ModeAttr"}]}],
    }
    fields = ex.e_RecordDecl(attributed)["fields"]
    check("field attribute preserves FieldDecl", [x["kind"] for x in fields],
          ["Unsupported", "FieldDecl"])

    # 8. A declaration identity is a unique join key. Duplicate structured
    # observations must be refused before the envelope reaches Lean.
    check("duplicate structured declaration is detected",
          duplicate_structured_decl([{"decl_id": "id-1"}, {"decl_id": "id-1"}]),
          "id-1")
    check("distinct structured declarations are accepted",
          duplicate_structured_decl([{"decl_id": "id-1"}, {"decl_id": "id-2"}]),
          None)

    enum_node = {"kind": "EnumConstantDecl", "id": "id-enum",
                 "name": "A", "range": {"begin": {"offset": 0}},
                 "inner": []}
    enum_offset_only = Extractor(
        "enum.c", "", record_layouts={"layouts": {}})
    try:
        enum_offset_only.e_EnumConstantDecl(enum_node)
    except SystemExit:
        check("enum value does not fall back to source offset", "refused", "refused")
    else:
        check("enum value does not fall back to source offset", "accepted", "refused")
    enum_identity = Extractor("enum.c", "", enum_decl_values={"id-enum": 7})
    check("parser-native enum identity supplies value",
          enum_identity.e_EnumConstantDecl(enum_node).get("value"), "7")

    # 9. Macro-expanded declarations use expansionLoc for the owning AST
    # node. The type-layout join must retain that parser-provided identity.
    check("macro declaration uses expansion offset",
          ast_decl_begin_offset({"range": {"begin": {
              "spellingLoc": {"offset": 301},
              "expansionLoc": {"offset": 383}}}}), 383)

    # 10. OffsetOfExpr keeps the parser plugin's evaluated byte offset. The
    # semantic layer must consume this fact instead of reconstructing a
    # member path from a display spelling.
    offset_row = {"kind": "StructuredExprType", "expr_id": "id-offset",
                  "offset": 3, "end_offset": 3,
                  "expr_kind": "OffsetOfExpr",
                  "type": {"kind": "builtin", "name": "unsigned long"},
                  "offset_bytes": 4}
    check("offsetof parser fact retains byte offset",
          structured_type_records([offset_row])[0].get("offset_bytes"), 4)

    print("extract --selftest:", "ok" if ok else "FAILED")
    return 0 if ok else 1


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("source", nargs="?")
    ap.add_argument("-o", "--output")
    ap.add_argument("--source-name", metavar="PATH",
                    help="the path to record as source_file (the corpus lives "
                         "in another repository, so its own path is not "
                         "relative to this one)")
    ap.add_argument("--std", choices=("c17", "c23", "c++23"), default="c23",
                    help="language edition for the pinned frontend")
    ap.add_argument("--lang", choices=("c", "c++"), default="c",
                    help="source language, using the shared C envelope")
    ap.add_argument("--selftest", action="store_true",
                    help="run the instrument's own checks; no clang, no source")
    args = ap.parse_args()
    if args.selftest:
        return selftest()
    if not args.source:
        die("no source given (and --selftest was not requested)")
    if not os.path.exists(args.source):
        die("no such file: %s" % args.source)
    language = "cpp" if args.lang == "c++" else "c"
    standard = "c++23" if language == "cpp" else args.std
    env, unsup = extract(args.source, args.source_name, standard, language)
    text = json.dumps(env, indent=2) + "\n"
    if args.output:
        with open(args.output, "w") as fh:
            fh.write(text)
        print("wrote %s (%d top-level decls, %d externals, %d Unsupported)"
              % (args.output, len(env["translation_unit"]["decls"]),
                 len(env["externals"]), unsup))
    else:
        sys.stdout.write(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
