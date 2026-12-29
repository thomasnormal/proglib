import LeanModels.C.Load
import LeanModels.C.C23

/-!
# `c-torture-run` — inch 6's batch driver, and the tier's first NUMBER

`docs/c23-goal.md` §4.2 specced a scoreboard and did not build one. This
is it: a `lean_exe` that reads a MANIFEST of ingested `gcc.c-torture`
tests, runs each one's `main`, and prints one verdict per test followed by
the summary the tier's §9.0 number is read off.

## THE CORPUS IS NEVER IN THIS REPOSITORY

`gcc.c-torture` is **GPL-3.0-or-later** (`docs/c23-goal.md` §2, measured:
0 of the sampled files carry a per-file header, so they inherit GCC's).
`tools/c_corpus_fetch.py` fetches it AT A PIN into a cache OUTSIDE the
tree and refuses to write inside it; what the repository holds is a
manifest of **hashes and verdicts**, which is not the corpus. This driver
never sees a `.c` file — only the `c-0.1` envelopes the extractor
produced from one.

## THE ZEROES ARE NOT THE SAME ZERO

The summary distinguishes them, because a scoreboard that prints one `0`
for all of these is unreadable and, worse, unfalsifiable — it cannot tell
*"the model declined"* from *"nobody ran it."*

| state | what happened | whose fact |
| --- | --- | --- |
| `not-fetched` | the file was never obtained at the pin | the fetch |
| `not-parsed` | clang rejected it under the pinned profile | the FRONTEND |
| `not-ingested` | clang accepted it and the c-0.1 INGESTER refused the extractor's output | the EXTRACTOR/schema pair — neither the frontend nor the model |
| `runner-error` | the envelope could not be read at all | the plumbing (§4.2: an unexecutable test emits a row, never no row) |
| `refused` | the model saw it and declined — cause kept apart | the tier's frontier |
| `oracle-tests-compiler` | it reached `abort()` and a CONFORMING SEMANTICS MUST — the oracle is testing the compiler | **the ORACLE's shape, not the model's** |
| `timeout` | fuel ran out | the fuel bound |
| `failed` | the program reached `abort()` | **scored** |
| `passed` | `main` returned | **scored** |

**`oracle-tests-compiler` NEVER EMPTIES**, and that is what makes it a
state rather than a queue. Like the UB refusals it is part of what the
number MEANS: a conformance corpus contains tests a conforming semantics
must fail, and a scoreboard that cannot say so will eventually be "fixed"
into agreeing with them. Membership is by NAME in the pin, with the
citation, and the shape is re-derived from the AST — see
`hasDeclareCallDefine`.

**`scored = passed + failed`, and that is the oracle's own reading.**
`docs/c23-goal.md` §1.2: torture's verdict style is *exit status —
`abort()` on failure, fall off `main` on success*. Reaching `abort` is
therefore a RESULT, not a refusal to produce one: the program ran and its
own check failed. Pooling it with `refused` would hide the only failures
this scoreboard can currently see.
-/

namespace LeanModels.C.C23.Torture

open LeanModels.C

/-- What one test did. Constructors, not strings, so the summary buckets
on the TYPE and never by parsing prose (`Core`'s `RefusalCause` rule, one
level up). -/
inductive Verdict where
  | passed
  | passedViaExit                -- reached `exit(0)`: the ORACLE, not a libc model
  | failed                       -- reached `abort()`: the test's own check failed
  /-- The test reached `abort()` and a CONFORMING SEMANTICS MUST: the oracle is
  testing the compiler. Never scored, never a model gap. -/
  | oracleTestsCompiler (why : String)
  | refusedUB (what : String)
  | refusedLibc (name : String)
  | unsupported (what : String)
  | timeout
  | notParsed (why : String)      -- clang rejected it: the FRONTEND's fact
  | notIngested (why : String)    -- the extractor's output; the INGESTER's fact
  | runnerError (why : String)    -- neither: the plumbing failed
  | notFetched
deriving Repr, Inhabited, BEq

/-- Is this a SCORE — a verdict the oracle can read — as opposed to an
absence of one? -/
def Verdict.isScored : Verdict → Bool
  | .passed | .passedViaExit | .failed => true
  | _ => false

def Verdict.token : Verdict → String
  | .passed => "passed"
  | .passedViaExit => "passed"
  | .failed => "failed"
  | .oracleTestsCompiler _ => "oracle-tests-compiler"
  | .refusedUB _ => "refused-ub"
  | .refusedLibc _ => "refused-libc"
  | .unsupported _ => "refused-unsupported"
  | .timeout => "timeout"
  | .notParsed _ => "not-parsed"
  | .notIngested _ => "not-ingested"
  | .runnerError _ => "runner-error"
  | .notFetched => "not-fetched"

def Verdict.detail : Verdict → String
  | .passed | .failed | .timeout | .notFetched => ""
  | .passedViaExit => "exit(0) — the oracle's success channel, not a libc model"
  | .oracleTestsCompiler w => w
  | .refusedUB w => w
  | .refusedLibc n => n
  | .unsupported w => w
  | .notParsed w => w
  | .notIngested w => w
  | .runnerError w => w

/-! ## The layout, from parser-native observations

Scalar and aggregate sizes are admitted only from Clang's `QualType` and
`TypeLayout` observations. The former spelling-based scalar table was deleted
because a type spelling is not a semantic type identity. Missing observations
remain an explicit layout absence. -/

/-- The unit's own typedefs, as a spelling map. A lookup, not a
computation — so resolving through it invents nothing. -/
def typedefsOf (envl : Envelope) : List (String × String) :=
  envl.unit.items.filterMap fun i => match i with
    | .decl (.typedef _ nm ty _ _ _) => some (nm, ty)
    | _ => none

def resolve (tds : List (String × String)) : Nat → String → String
  | 0, t => t
  | n + 1, t0 =>
      let t := t0
      match tds.find? (·.1 == t) with
      | some p => resolve tds n p.2
      | none => t

/-! ### The instrument's layout, from the profile's DECLARED rules

`2026-08-25-c-25` sized scalars, arrays, typedefs and qualifiers here and
left `struct` a named zero, on the ground that laying one out needs an
ALIGNMENT RULE and *"a layout computed from an undeclared rule is a
FABRICATED layout — the same defect as a fabricated column, one abstraction
up."*

That objection was to the rule being UNDECLARED, not to computing one. It
is declared now: `docs/c-profile.md` §4a pins natural alignment as the
profile fact `natural_alignment`, with a `_Static_assert` expression both
profiled hosts fold true, exactly as `int_32` and `long_64` are pinned.

> **A profile does not make an implementation-defined choice go away; it
> makes it ATTRIBUTABLE — and the distance between "we may not compute
> this" and "we compute it from a stated rule" is one probed fact.**

What is still a named zero: `_Alignas` and `#pragma pack` are outside the pin
and outside the modelled vocabulary. The extractor retains their clang
attribute nodes as `unsupported` children of the record, and the checked
record observation rejects unsupported layout, so every use refuses rather
than receiving a natural-alignment offset. Bit-fields use the separate checked
observations below. -/

/-- Round `off` up to a multiple of `al`. `al = 0` is not a alignment and is
returned unchanged rather than dividing by zero. -/
def roundUp (off al : Nat) : Nat :=
  if al == 0 then off else ((off + al - 1) / al) * al

/- The unit's record declarations, tag → members in DECLARATION ORDER.
§6.7.2.1p18 requires increasing addresses in declaration order, so the order
is the standard's and not a convenience.

Checked `ASTRecordLayout` observations are admitted below, where the evaluator
reads and updates the dumped bit ranges. A record without a checked observation
has no size or member offsets, so every use refuses. No ABI packing rule is
reconstructed from a type spelling. -/

/- These parser attributes affect representation, but the identity-joined
   `RecordLayout` observation carries the frontend's exact answer. They may
   therefore pass only on the observed path; the spelling-based fallback
   still treats every unsupported child as a refusal, so no ABI rule is
   inferred when the observation is absent. -/
def recordHasBlockingUnsupported (fields : List Decl) : Bool :=
  fields.any fun d => match d with
    | .unsupported kind _ _ =>
        kind != "AlignedAttr" && kind != "PackedAttr" && kind != "ModeAttr" &&
        kind != "MaxFieldAlignmentAttr" && kind != "IndirectFieldDecl"
    | _ => false

mutual
def stmtDeclsList : List Stmt → List Decl
  | [] => []
  | s :: ss => stmtDecls s ++ stmtDeclsList ss

def stmtDecls : Stmt → List Decl
  | .compound body _ => stmtDeclsList body
  | .decl ds _ => ds
  | .ifS _ t none _ => stmtDecls t
  | .ifS _ t (some e) _ => stmtDecls t ++ stmtDecls e
  | .forS none _ _ b _ => stmtDecls b
  | .forS (some i) _ _ b _ => stmtDecls i ++ stmtDecls b
  | .whileS _ b _ | .doS b _ _ | .label _ b _ => stmtDecls b
  | .switchS _ b _ => stmtDecls b
  | .caseS _ b _ | .caseRange _ _ b _ | .defaultS b _ => stmtDecls b
  | _ => []
end

/-! Record declarations are parser-native children of their enclosing record,
not separate translation-unit items.  Keep the declaration itself and flatten
its child declarations so the identity-backed layout table can index nested
named and anonymous records without reconstructing a type spelling. -/
mutual
def declTree : Decl → List Decl
  | d@(.record _ _ fields _ _ _ _) => d :: declsTree fields
  | d => [d]

def declsTree : List Decl → List Decl
  | [] => []
  | d :: ds => declTree d ++ declsTree ds
end

def allDecls (envl : Envelope) : List Decl :=
  let rec nested : List TopLevel → List Decl
    | [] => []
    | .decl d :: rest => declTree d ++ nested rest
    | .fn f :: rest => (f.body.map stmtDecls |>.getD []).flatMap declTree ++ nested rest
    | .namespace _ items :: rest => nested items ++ nested rest
  nested envl.unit.items

/-! The predecessor map is derived directly from the ingested declaration
tree.  It is carried into every function frame so an `extern` in one block
can follow a parser-linked chain whose earlier declaration lived in a sibling
block. -/
def declarationPredecessors (envl : Envelope) :
    List (LeanModels.C.DeclarationId × Option LeanModels.C.DeclarationId) :=
  (allDecls envl).filterMap fun d => match d with
    | .var (some id) _ _ _ _ _ _ _ _ (some previous) => some (id, some previous)
    | .var (some id) _ _ _ _ _ _ _ _ none => some (id, none)
    | _ => none

def isFileScopeExtern : LeanModels.C.Decl → Bool
  | .var _ _ _ (some "extern") _ _ _ _ _ _ => true
  | _ => false

/-- Frontend layout observations are keyed by Clang declaration identity. -/
def observedRecordLayouts (envl : Envelope) :
    List (DeclarationId × RecordLayout) :=
  let ds := allDecls envl
  ds.filterMap fun d => match d with
    | .record (some id) _ _ _ (some layout) _ _ => some (id, layout)
    | _ => none

def observedRecordLayout? (envl : Envelope) (id : DeclarationId) :
    Option RecordLayout :=
  (observedRecordLayouts envl).find? (fun entry => entry.1 == id) |>.map (·.2)

def recordLayoutWellFormed (layout : RecordLayout) : Bool :=
  (layout.tagKind == "struct" || layout.tagKind == "union") &&
  layout.tokenLength > 0 &&
  layout.fields.all (fun field =>
    field.offsetBits % 8 == 0 || field.bitfield)

/-- Byte extent of one frontend-observed member.  The extent is the distance
to the next observed member, or the record's end for the last member; unions
therefore use the record size.  This consumes Clang's offsets and size and
does not inspect a member type spelling. -/
def recordFieldSize (layout : RecordLayout) (field : String) : Option Nat :=
  let rec seek : List RecordLayoutField → Option Nat
    | [] => none
    | current :: rest =>
        if current.name != field then seek rest
        else
          match rest.find? (fun next => next.offsetBits > current.offsetBits) with
          | some next => some ((next.offsetBits - current.offsetBits) / 8)
          | none => some (layout.sizeBytes - current.offsetBits / 8)
  seek layout.fields

def recordLayoutMatchesFields : List Decl → List RecordLayoutField → Bool
  | [], [] => true
  | .record _ _ _ _ _ _ _ :: .field none _ _ _ _ _ _ :: ds, field :: fs =>
      -- An anonymous aggregate is represented twice by Clang's tree: the
      -- child RecordDecl and its nameless FieldDecl.  The layout dump has
      -- one blank slot for that aggregate, so consume both parser nodes.
      if field.name == "" then recordLayoutMatchesFields ds fs
      else false
  | .field name _ bits _ _ _ _ :: ds, field :: fs =>
      (match name with
       | some nm => field.name == nm
       | none => field.name == "") &&
      field.bitfield == bits.isSome &&
      (match bits, field.widthBits with
       | some width, some observed => width == observed
       | none, none => true
       | _, _ => false) &&
      recordLayoutMatchesFields ds fs
  | .record _ _ _ _ _ _ _ :: ds, field :: fs =>
      -- Clang emits one blank layout entry for an anonymous aggregate
      -- member.  The child RecordDecl and its nameless FieldDecl are two
      -- parser nodes for that one entry.  Drop only the child and leave the
      -- blank layout entry for the FieldDecl so its declaration identity can
      -- resolve the offset later.
      recordLayoutMatchesFields ds (field :: fs)
  | .record .. :: ds, fs => recordLayoutMatchesFields ds fs
  | .unsupported .. :: ds, fs => recordLayoutMatchesFields ds fs
  | _ :: ds, fs => recordLayoutMatchesFields ds fs
  | _, _ => false

def checkedRecordLayout? (fields : List Decl) (layout : RecordLayout) :
    Option RecordLayout :=
  if recordLayoutWellFormed layout &&
      recordLayoutMatchesFields fields layout.fields then some layout else none

#guard recordLayoutMatchesFields [.field (some "a") "int" none none none default none, .record none none [] [] none default none, .field (some "b") "int" none none none default none] [{ name := "a", offsetBits := 0, bitfield := false }, { name := "b", offsetBits := 32, bitfield := false }]
#guard ("union (unnamed at x)".startsWith "union (unnamed")
#guard ("struct (unnamed struct at x:41:17)".startsWith "struct (unnamed")
#guard ("union (unnamed union at x:27:9)".startsWith "union (unnamed")

/-! A checked, identity-backed aggregate fact.  The type key is only the
spelling Clang itself attached to the declaration (`struct S`/`union U`);
the fact is admitted only after the declaration id and every field have
matched the parser-native layout observation above.  No size or offset is
reconstructed from that spelling. -/
def observedRecordFacts (envl : Envelope) :
    List (String × List (String × String) × RecordLayout) :=
  let ds := allDecls envl
  let nestedFacts := fun fields : List Decl =>
    fields.flatMap fun child => match child with
      | .record (some childRecordId) none nested _ (some layout) childSpan _ =>
          match fields.find? (fun f => match f with
            | .field _ _ty _ _ (some rid) fspan _ =>
                rid == childRecordId ||
                  (fspan.line == childSpan.line && fspan.col == childSpan.col)
            | .field _ _ty _ _ none fspan _ =>
                fspan.line == childSpan.line && fspan.col == childSpan.col
            | _ => false) with
          | some (.field _ ty _ _ _ _ _) =>
              match checkedRecordLayout? nested layout with
              | some checked =>
                  let members := nested.filterMap fun field => match field with
                    | .field name mty _ _ _ _ _ => some (name.getD "", mty)
                    | _ => none
                  let keyTy := ty
                  [(keyTy, members, checked)]
              | none => []
          | _ => []
      | _ => []
  let nestedFacts2 := fun fields : List Decl =>
    nestedFacts fields ++ fields.flatMap (fun child => match child with
      | .record _ _ nested _ _ _ _ => nestedFacts nested
      | _ => [])
  let facts := ds.filterMap fun d => match d with
    | .record (some recordId) (some nm) fields _ (some _) _ _ =>
        match observedRecordLayout? envl recordId |>.bind (checkedRecordLayout? fields) with
        | none => none
        | some checked =>
            if recordHasBlockingUnsupported fields then none
            else
              let tag := if checked.tagKind == "union" then "union " else "struct "
              let members := fields.filterMap fun field => match field with
                | .field name ty _ _ _ _ .. => some (name.getD "", ty)
                | _ => none
              some (tag ++ nm, members, checked)
    | .record (some recordId) none fields _ (some layout) sp .. =>
        -- Clang gives an anonymous record its declaration identity and
        -- parser-native layout, while the typedef on the same source line
        -- supplies the language-visible type name.  Join those two AST
        -- declarations by their frontend span; never infer a name from
        -- source text or ABI spelling.
        let varTy? := ds.find? (fun q => match q with
          | .var _ _ _ _ _ (some rid) _ _ .. => rid == recordId
          | _ => false) |>.bind (fun q => match q with
            | .var _ _ ty _ _ _ _ _ .. => some ty
            | _ => none)
        match varTy? with
        | some ty =>
            match checkedRecordLayout? fields layout with
            | none => none
            | some checked =>
                if recordHasBlockingUnsupported fields then none
                else
                  let members := fields.filterMap fun field => match field with
                    | .field name ty _ _ _ _ .. => some (name.getD "", ty)
                    | _ => none
                  let keyTy := ty
                  some (keyTy, members, checked)
        | none => match ds.find? (fun q => match q with
          | .typedef _ nm ty _ tsp .. =>
              tsp.line == sp.line && (ty == "struct " ++ nm || ty == "union " ++ nm)
          | _ => false) with
        | some (.typedef _ nm _ _ _ ..) =>
            match checkedRecordLayout? fields layout with
            | none => none
            | some checked =>
                if recordHasBlockingUnsupported fields then none
                else
                  let members := fields.filterMap fun field => match field with
                    | .field name ty _ _ _ _ .. => some (name.getD "", ty)
                    | _ => none
                  let tag := if checked.tagKind == "union" then "union " else "struct "
                  some (tag ++ nm, members, checked)
        | some _ => none
        | none => none
    | _ => none
  facts ++ ds.flatMap (fun d => match d with
    | .record _ _ fields _ _ _ _ => nestedFacts2 fields
    | _ => [])


#guard recordLayoutWellFormed {
  offset := 0, tokenLength := 1, name := "S", tagKind := "struct",
  sizeBytes := 1, alignmentBytes := 1, fields := [] }

/-! **SIZE AND ALIGNMENT** come from parser-native observations.  The former
recursive spelling-based computation was removed because it reconstructed ABI
rules from `String` text.  Missing observations remain a loud layout absence. -/

/-- The layout for ONE test, built from its own envelope. -/
def layoutFor (envl : Envelope) : Layout :=
  let ds := allDecls envl
  let tds := typedefsOf envl
  let observed := observedRecordFacts envl
  let structuredRecordIdFor := fun did =>
    let type := (envl.structuredTypeFor did).bind
      (LeanModels.Clang.QualType.resolveTypedefs
        (fun handle => envl.structuredTypeFor { value := handle.value }) 32)
    match type.map LeanModels.Clang.QualType.unqualified with
    | some (.record handle) => some { value := handle.value }
    | _ => none
  let declFieldOff := fun did f =>
    let recordFact := fun (rid : DeclarationId) =>
      match ds.find? (fun q : Decl => match q with
        | .record (some rrid) _ .. => rrid == rid
        | _ => false) with
      | some (.record (some rrid) _ fields ..) =>
          match observedRecordLayout? envl rrid |>.bind (checkedRecordLayout? fields) with
          | some checked =>
              checked.fields.find? (fun field : RecordLayoutField => field.name == f)
                |>.map (fun field : RecordLayoutField => field.offsetBits / 8)
          | none => none
      | _ => none
    recordFact did |>.orElse (fun _ =>
      match ds.find? (fun q : Decl => match q with
        | .var (some vid) _ _ _ _ (some rid) _ _ _ .. => vid == did
        | _ => false) with
      | some (.var _ _ _ _ _ (some rid) _ _ _ ..) => recordFact rid
      | _ => structuredRecordIdFor did |>.bind (fun rid => recordFact rid))
  let parentRecordIdFor := fun did =>
    if (observedRecordLayout? envl did).isSome then some did else
      match ds.find? (fun q => match q with
        | .var (some vid) _ _ _ _ rid _ _ _ .. => vid == did && rid.isSome
        | _ => false) with
      | some (.var _ _ _ _ _ (some rid) _ _ _ ..) => some rid
      | _ => structuredRecordIdFor did
  let observedParentRecordFor := fun did =>
    (parentRecordIdFor did).bind (fun rid => ds.find? (fun q => match q with
      | .record (some rrid) _ _ _ (some _) _ _ => rrid == rid
      | _ => false))
  let memberRecordDeclFor := fun (did : DeclarationId) (fieldName : String) =>
    match parentRecordIdFor did with
    | some parentId =>
        match ds.find? (fun q => match q with
          | .record (some rid) _ .. => rid == parentId
          | _ => false) with
        | some (.record _ _ fields ..) =>
            match fields.find? (fun field => match field with
              | .field (some name) _ _ _ _ _ _ => name == fieldName
              | _ => false) with
            | some (.field _ _ _ (some fieldId) _ _ _) =>
                match (envl.structuredTypeFor fieldId).map LeanModels.Clang.QualType.unqualified with
                | some (.record handle) => some { value := handle.value }
                | _ => none
            | _ => none
        | _ => none
    | none => none
  let observedMembersDeclFor := fun (did : DeclarationId) =>
    let fromRecord := fun (rid : DeclarationId) =>
      match ds.find? (fun q => match q with
        | .record (some rrid) _ .. => rrid == rid
        | _ => false) with
      | some (.record (some rrid) _ fields ..) =>
          match observedRecordLayout? envl rrid |>.bind (checkedRecordLayout? fields) with
          | some _ => some (fields.filterMap fun (field : Decl) => match field with
              | .field name mty _ _ _ _ _ => some (name.getD "", mty)
              | _ => none)
          | none => none
      | _ => none
    (fromRecord did).orElse (fun _ => (structuredRecordIdFor did).bind fromRecord)
      |>.orElse (fun _ => (parentRecordIdFor did).bind fromRecord)
  let observedFor := fun t : String =>
    -- Parser-native observations use the exact Clang type key. Legacy
    -- normalization remains confined to the fallback layout path.
    observed.find? (fun row => row.1 == t)
  -- Legacy type-spelling pointee lookup is deliberately absent. Member
  -- layout is keyed by the parser's declaration identity, and an envelope
  -- lacking that observation must refuse instead of peeling a display spelling.
  let observedPointeeFor : String → Option (String × List (String × String) × RecordLayout) :=
    fun _ => none
  let observedFieldSizeFor := fun (t : String) (f : String) =>
    match observedPointeeFor t with
    | some (_, _, layout) => recordFieldSize layout f
    | none => none
  let fieldDeclForRecord := fun (rid : DeclarationId) (f : String) =>
    match ds.find? (fun q : Decl => match q with
    | .record (some rrid) _ _ _ (some _) _ _ => rrid == rid
      | _ => false) with
    | some (.record _ _ fields _ ..) =>
        fields.find? (fun q : Decl => match q with
          | .field name _ _ _ _ _ _ => name.getD "" == f
          | _ => false) |>.bind (fun q => match q with
            | .field _ _ _ (some fieldId) _ _ _ => some fieldId
            | _ => none)
    | _ => none
  let fieldTypeSizeFor := fun (rid : DeclarationId) (f : String) =>
    (fieldDeclForRecord rid f).bind (fun fieldId =>
      (envl.structuredTypeFor fieldId).bind (fun type =>
        objectSizeOfStructured type (fun handle =>
          (observedRecordLayout? envl { value := handle.value }).map (·.sizeBytes))))
  let observedFieldSizeDeclFor := fun (did : DeclarationId) (f : String) =>
    match ds.find? (fun q => match q with
    | .record (some rrid) _ _ _ (some _) _ _ => rrid == did
      | .var (some vid) _ _ _ _ (some rid) _ _ _ .. => vid == did &&
          ds.any (fun r => match r with
    | .record (some rrid) _ _ _ (some _) _ _ => rrid == rid
            | _ => false)
      | _ => false) with
    | some (.record _ _ _ _ (some layout) ..) =>
        fieldTypeSizeFor did f |>.orElse (fun _ =>
          if layout.tagKind == "union" then none else recordFieldSize layout f)
    | some (.var _ _ _ _ _ (some rid) _ _ _ ..) =>
        match ds.find? (fun q => match q with
          | .record (some rrid) _ _ _ (some _) _ _ => rrid == rid
          | _ => false) with
        | some (.record _ _ _ _ (some layout) ..) =>
            fieldTypeSizeFor rid f |>.orElse (fun _ =>
              if layout.tagKind == "union" then none else recordFieldSize layout f)
        | _ => none
    | _ => none
  let observedFieldDeclFor := fun (did : DeclarationId) (f : String) =>
    let fromRecord := fun (rid : DeclarationId) =>
      match ds.find? (fun q => match q with
        | .record (some rrid) _ _ _ (some _) _ _ => rrid == rid
        | _ => false) with
      | some (.record _ _ fields _ ..) =>
          fields.find? (fun q : Decl => match q with
            | .field name _ _ _ _ _ _ => name.getD "" == f
            | _ => false) |>.bind (fun q => match q with
              | .field _ _ _ (some fieldId) _ _ _ => some fieldId
              | _ => none)
      | _ => none
    match fromRecord did with
    | some fieldId => some fieldId
    | none =>
        match ds.find? (fun q : Decl => match q with
          | .var (some vid) _ _ _ _ (some rid) _ _ _ .. => vid == did
          | _ => false) with
        | some (.var _ _ _ _ _ (some rid) _ _ _ ..) => fromRecord rid
        | _ => none
  let observedFieldStructuredDeclFor := fun (did : DeclarationId) (f : String) =>
    match observedParentRecordFor did with
    | some (.record _ _ fields _ ..) =>
        fields.find? (fun q => match q with
          | .field name _ _ _ _ _ _ => name.getD "" == f
          | _ => false) |>.bind (fun q => match q with
            | .field _ _ _ _ _ _ structured => structured
            | _ => none)
    | _ => none
  let observedFieldBitsDeclFor := fun (did : DeclarationId) (f : String) =>
    match observedParentRecordFor did with
    | some (.record _ _ fields _ (some layout) ..) =>
        (checkedRecordLayout? fields layout).bind fun checked =>
          checked.fields.find? (fun field => field.name == f)
            |>.filter (·.bitfield)
            |>.bind (fun field => field.widthBits.map (fun width => (field.offsetBits, width)))
    | _ => none
  let observedFlexibleDeclFor := fun (did : DeclarationId) (f : String) =>
    let recordId := (ds.find? (fun q => match q with
      | .var (some vid) _ _ _ _ (some _) _ _ _ .. => vid == did
      | _ => false)).bind (fun q => match q with
        | .var _ _ _ _ _ (some rid) _ _ _ .. => some rid
        | _ => none) |>.orElse (fun _ => structuredRecordIdFor did)
    match recordId with
    | some rid =>
        match ds.find? (fun q => match q with
          | .record (some rrid) _ .. => rrid == rid
          | _ => false) with
        | some (.record (some rrid) _ _ _ ..) =>
            match observedRecordLayout? envl rrid with
            | some layout => layout.fields.find? (fun field => field.name == f)
                |>.map (·.incompleteArray) |>.getD false
            | none => false
        | _ => false
    | _ => false
  let observedTerminalDeclFor := fun (did : DeclarationId) (name : String) =>
    match observedParentRecordFor did with
    | some (.record _ _ fields _ (some layout) ..) =>
        match checkedRecordLayout? fields layout with
        | some checked =>
            if checked.tagKind == "union" then checked.fields.any (·.name == name)
            else checked.fields.getLast?.any (·.name == name)
        | none => false
    | _ => false
  let observedFieldOffType := fun (t : String) (memberTy : String) =>
    match observedPointeeFor t with
    | some (_, members, layout) =>
        let rec seek : List (String × String) → List RecordLayoutField → Option Nat
          | (_, ty) :: ms, field :: fs =>
              if ty == memberTy then some (field.offsetBits / 8)
              else seek ms fs
          | _, _ => none
        seek members layout.fields
    | none => none
  let observedFieldOffTypeDeclFor := fun (did : DeclarationId) (memberTy : String) =>
    match ds.find? (fun q => match q with
      | .var (some vid) _ _ _ _ (some rid) _ _ _ .. => vid == did &&
          ds.any (fun r => match r with
            | .record (some rrid) _ _ _ (some _) _ _ => rrid == rid
            | _ => false)
      | _ => false) with
    | some (.var _ _ _ _ _ (some rid) _ _ _ ..) =>
        match ds.find? (fun q => match q with
          | .record (some rrid) _ fields _ (some layout) _ _ .. => rrid == rid
          | _ => false) with
        | some (.record (some rrid) _ fields _ (some _) ..) =>
            match observedRecordLayout? envl rrid |>.bind (checkedRecordLayout? fields ·) with
            | some layout =>
                let members := fields.filterMap fun field => match field with
                  | .field name mty _ _ _ _ _ => some (name.getD "", mty)
                  | _ => none
                let rec seekDecl : List (String × String) → List RecordLayoutField → Option Nat
                  | (_, ty) :: ms, field :: fs =>
                      if ty == memberTy then some (field.offsetBits / 8)
                      else seekDecl ms fs
                  | _, _ => none
                seekDecl members layout.fields
            | none => none
        | _ => none
    | _ => none
  let observedFieldOffStructuredDeclFor :=
    fun (did : DeclarationId) (memberType : LeanModels.Clang.QualType) =>
      let fromRecord := fun (rid : DeclarationId) =>
        match ds.find? (fun q : Decl => match q with
          | .record (some rrid) _ _ _ (some _) _ _ => rrid == rid
          | _ => false) with
        | some (.record (some rrid) _ fields _ (some layout) ..) =>
            match observedRecordLayout? envl rrid |>.bind (checkedRecordLayout? fields) with
            | some checked =>
                let rec seekStructured : List Decl → List RecordLayoutField → Option Nat
                  | [], _ => none
                  | .field _ _ _ _ _ _ structured :: rest, field :: layoutRest =>
                      if structured.map LeanModels.Clang.QualType.unqualified ==
                          some memberType.unqualified then some (field.offsetBits / 8)
                      else seekStructured rest layoutRest
                  | .record _ _ _ _ _ _ _ :: rest, field :: layoutRest =>
                      seekStructured rest (field :: layoutRest)
                  | .unsupported _ _ _ :: rest, layoutFields => seekStructured rest layoutFields
                  | _ :: rest, layoutFields => seekStructured rest layoutFields
                seekStructured fields checked.fields
            | none => none
        | _ => none
      fromRecord did
  let observedDeclSize := fun id : DeclarationId =>
    envl.typeLayouts.find? (fun row => row.declaration == some id) |>.bind fun row =>
      if row.boundDeclaration.isSome || row.boundExpression.isSome then none else some row.sizeBytes
  let observedRecordSizeDecl := fun id : DeclarationId =>
    observedRecordLayout? envl id |>.map (·.sizeBytes)
  let observedDeclPointeeSize := fun id : DeclarationId =>
    envl.typeLayouts.find? (fun row => row.declaration == some id) |>.bind (·.pointeeSizeBytes)
  let observedDeclElementSize := fun id : DeclarationId =>
    envl.typeLayouts.find? (fun row => row.declaration == some id) |>.bind (·.elementSizeBytes)
  let observedVlaElementSize := fun id : DeclarationId =>
    envl.typeLayouts.find? (fun row => row.boundDeclaration == some id) |>.bind (·.elementSizeBytes)
  let observedVlaBoundDecl := fun id : DeclarationId =>
    envl.typeLayouts.find? (fun row => row.declaration == some id) |>.bind (·.boundDeclaration)
  let observedVlaBoundExprKind := fun id : DeclarationId =>
    envl.typeLayouts.find? (fun row => row.declaration == some id && row.boundExpressionKind.isSome)
      |>.bind (·.boundExpressionKind)
  let observedVlaBoundExpr := fun id : DeclarationId =>
    envl.typeLayouts.find? (fun row => row.declaration == some id && row.boundExpression.isSome)
      |>.bind (·.boundExpression)
  let observedVlaBoundExprs := fun id : DeclarationId =>
    envl.typeLayouts.find? (fun row => row.declaration == some id && !row.boundExpressions.isEmpty)
      |>.map (·.boundExpressions)
  let observedVlaBoundExprType := fun ty : String =>
    (envl.typeLayouts.find? (fun row => row.ty == ty && row.boundExpression.isSome)
      |>.bind (·.boundExpression)).orElse (fun _ =>
        (allDecls envl).find? (fun decl => match decl with
          | .typedef _ name underlying _ _ _ => name == ty
          | _ => false) |>.bind (fun decl => match decl with
          | .typedef _ _ underlying _ _ _ =>
              envl.typeLayouts.find? (fun row => row.ty == underlying && row.boundExpression.isSome)
                |>.bind (·.boundExpression)
          | _ => none))
  let observedExprType := fun offset : Nat =>
    envl.structuredExprTypes.find? (fun row => row.offset == offset) |>.map (·.type)
  let observedExprTypeAt := fun (offset : Nat) (endOffset : Option Nat) (kind : String) (_expected : String) =>
    let rows := envl.structuredExprTypes.filter (fun row =>
      row.offset == offset && row.endOffset == endOffset &&
      (kind.isEmpty || row.kind.isEmpty || row.kind == kind))
    match rows with
    | [row] => some row.type
    | _ => none
  let observedUnionDeclFor := fun (did : DeclarationId) =>
    match observedParentRecordFor did with
    | some (.record _ _ fields _ (some layout) ..) =>
        (checkedRecordLayout? fields layout).map (·.tagKind == "union") |>.getD false
    | _ => false
  let flexibleExtraFor := fun (did : DeclarationId) =>
    let rec findExtra : List (String × String) → List Expr → Option Nat
      | (name, _) :: members, initializer :: initializers =>
          match observedFlexibleDeclFor did name with
          | true =>
              match initializer, observedFieldStructuredDeclFor did name with
              | .initList values _ _ _ _ _, some (.array element none) =>
                  objectSizeOfStructured element
                    (fun handle => observedRecordSizeDecl { value := handle.value })
                    |>.map (· * values.length)
              | _, _ => none
          | false => findExtra members initializers
      | _, _ => none
    match ds.find? (fun q => match q with
      | .var (some declaration) _ _ _ (some (.initList ..)) _ _ _ _ .. => declaration == did
      | _ => false) with
    | some (.var _ _ _ _ (some (.initList inits _ _ _ _ _)) (some owner) _ _ _ ..) =>
        observedMembersDeclFor owner |>.bind (fun members => findExtra members inits)
    | _ => none
  { zeroNullPointer := envl.zeroNullPointer
    declSize := observedDeclSize
    recordSizeDecl := observedRecordSizeDecl
    recordAlignmentDecl := fun id => (observedRecordLayout? envl id).map (·.alignmentBytes)
    structuredType := fun id => envl.structuredTypeFor id
    structuredExprType := observedExprType
    structuredExprTypeAt := observedExprTypeAt
    pointeeSizeDecl := observedDeclPointeeSize
    elementSizeDecl := observedDeclElementSize
    vlaElementSizeDecl := observedVlaElementSize
    vlaBoundDecl := observedVlaBoundDecl
    vlaBoundExprKind := observedVlaBoundExprKind
    vlaBoundExpr := observedVlaBoundExpr
    vlaBoundExprs := observedVlaBoundExprs
    vlaBoundExprType := observedVlaBoundExprType
    typeExpr := fun did : DeclarationId =>
      envl.typeLayouts.find? (fun row => row.declaration == some did)
        |>.bind (·.typeExpression)
    typeofExpr := fun did : DeclarationId =>
      envl.typeLayouts.find? (fun row => row.declaration == some did)
        |>.bind (·.typeofExpression)
    fieldSizeDecl := observedFieldSizeDeclFor
    fieldStructuredDecl := observedFieldStructuredDeclFor
    fieldDecl := observedFieldDeclFor
    fieldBitsDecl := observedFieldBitsDeclFor
    flexibleFieldDecl := observedFlexibleDeclFor
    flexibleInitializerExtra := flexibleExtraFor
    terminalFieldDecl := observedTerminalDeclFor
    fieldOffTypeDecl := observedFieldOffTypeDeclFor
    fieldOffStructuredDecl := observedFieldOffStructuredDeclFor
    fieldOffDecl := declFieldOff
    isUnionDecl := observedUnionDeclFor
    membersDecl := observedMembersDeclFor
    memberRecordDecl := memberRecordDeclFor
  }
/-- Peel the conversions a value arrives wrapped in. -/
def peelVal : Expr → Expr
  | .implicitCast _ s _ _ .. => peelVal s
  | .cast _ s _ _ .. => peelVal s
  | .paren s _ _ .. => peelVal s
  | e => e

/-- **THE ORACLE GUARD.** `exit(n)` is the verdict channel, not a library
call this tier models — but the refusal carries only the NAME, and
`exit(0)` and `exit(1)` are opposite verdicts. So an `exit` refusal is
read as success only when every `exit` in the translation unit takes
exactly one argument that peels to the literal `0`.

A program with any other `exit` is NOT scored: we could not tell which one
was reached, and guessing is the pooling §3.1 forbids.

Measured when it was written: all 36 tests that refused on `exit` contain
`exit(0)` and nothing else, so this guard is free today. It is here
because it is what makes the reading honest rather than lucky. -/
def constInt : Expr → Option Int
  | .paren sub _ _ .. => constInt sub
  | .implicitCast _ sub _ _ .. => constInt sub
  | .cast _ sub _ _ .. => constInt sub
  | .intLit v _ _ .. => v.toInt?
  | .charLit v _ _ .. => v.toInt?
  | .binop op l r _ _ .. => do
      let a ← constInt l
      let b ← constInt r
      match op with
      | "+" => some (a + b)
      | "-" => some (a - b)
      | "*" => some (a * b)
      | "==" => some (if a == b then 1 else 0)
      | "!=" => some (if a != b then 1 else 0)
      | "<" => some (if a < b then 1 else 0)
      | ">" => some (if a > b then 1 else 0)
      | "<=" => some (if a ≤ b then 1 else 0)
      | ">=" => some (if a ≥ b then 1 else 0)
      | _ => none
  | _ => none

def exitIsAlwaysZero (envl : Envelope) : Bool :=
  envl.unit.exprs.all fun e => match e with
    | .call callee args _ _ .. =>
        if calleeNameOf callee == "exit" then
          match args with
          | [a] => match constInt (peelVal a) with
                   | some 0 => true
                   | _ => false
          | _ => false
        else true
    | _ => true

/-- **§6.2.1p4 + §6.7.10p10 — build the unit's file-scope objects.**

Returns the environment a frame starts in. Three cases, and the third is
the one that had to be thought about:

* **no initializer** → `allocZeroed`. §6.7.10p10: an object with static
  storage duration and no initializer is zero-initialized. Exact, and no
  evaluation is involved.
* **an initializer** → `alloc` (bytes INDETERMINATE) and then the tier's
  own `initObject`. The object is not pre-zeroed: if the initializer
  cannot be run the refusal propagates and names itself, and a read of a
  half-built object would refuse on `J.2(11)` rather than return a
  fabricated 0.
* **a type the layout cannot size** → the object is SKIPPED and stays
  unbound. That is deliberate: binding it would need a size, and inventing
  one is the fabricated-layout defect. A test that never touches it is
  unaffected; a test that does gets the same loud `unbound name` it got
  before, which is the honest message for "the instrument could not build
  this object".

Earlier globals are in scope for later initializers, which is §6.2.1p4's
"to the end of the translation unit" doing its own work. -/
def setupGlobalsWithIds (fuel : Nat) (lay : Layout)
    (enumIds : List (LeanModels.C.DeclarationId × Int)) :
    List LeanModels.C.Decl → Env → IdEnv → ExecM (Env × IdEnv)
  | [], acc, ids => pure (acc, ids)
  | d :: ds, acc, ids =>
    match d with
    | .var declaration nm ty storage init _recordId _vaList _ structuredType .. =>
        match acc.lookup? nm with
        | some o =>
            let ids' := match declaration with
              | some id => (id, o) :: ids
              | none => ids
            match storage, init with
            | some "extern", _ => setupGlobalsWithIds fuel lay enumIds ds acc ids'
            | _, none => setupGlobalsWithIds fuel lay enumIds ds acc ids'
            | _, some e => do
                initObject fuel ({ env := acc, idEnv := ids', enumIds := enumIds, layout := lay } : Ctx).withCompoundInit
                  (Ptr.toObject o) ty e (declaration.bind lay.structuredTypeDecl) declaration
                setupGlobalsWithIds fuel lay enumIds ds acc ids'
        | none =>
          if storage == some "extern" then
            refuseUnsupported s!"extern object '{nm}' has no definition in the translation unit"
          else
            match lay.sizeAtStructured declaration ty structuredType with
            | none => setupGlobalsWithIds fuel lay enumIds ds acc ids
            | some sz =>
              let sz := sz + (declaration.bind lay.flexibleInitializerExtra).getD 0
              match init with
              | none => do
                  let m ← get
                  let (m', o) := m.allocZeroedStructured .static_ sz
                    (lay.storageTypeAt declaration ty)
                    (declaration.bind lay.structuredTypeDecl)
                  set m'
                  setupGlobalsWithIds fuel lay enumIds ds ((nm, o) :: acc)
                    (match declaration with
                    | some id => (id, o) :: ids
                    | none => ids)
              | some e => do
                  let m ← get
                  let (m', o) := m.allocStructured .static_ sz
                    (lay.storageTypeAt declaration ty)
                    (declaration.bind lay.structuredTypeDecl)
                  set m'
                  initObject fuel ({ env := acc, idEnv := ids, enumIds := enumIds, layout := lay } : Ctx).withCompoundInit
                    (Ptr.toObject o) ty e (declaration.bind lay.structuredTypeDecl) declaration
                  setupGlobalsWithIds fuel lay enumIds ds ((nm, o) :: acc)
                    (match declaration with
                    | some id => (id, o) :: ids
                    | none => ids)
    | _ => setupGlobalsWithIds fuel lay enumIds ds acc ids

def setupGlobals (fuel : Nat) (lay : Layout) :
    List LeanModels.C.Decl → Env → ExecM Env
  | decls, acc => (setupGlobalsWithIds fuel lay [] decls acc []).map Prod.fst

def resolveGlobalPredecessor (ids : IdEnv)
    (predecessors : List (LeanModels.C.DeclarationId × Option LeanModels.C.DeclarationId))
    (id : LeanModels.C.DeclarationId) : Option ObjId :=
  let rec walk : Nat → LeanModels.C.DeclarationId → Option ObjId
    | 0, _ => none
    | fuel + 1, current =>
        match ids.lookup? current with
        | some object => some object
        | none =>
            match predecessors.find? (fun row => row.1 == current) with
            | some (_, some predecessor) => walk fuel predecessor
            | _ =>
                match predecessors.find? (fun row => row.2 == some current) with
                | some (successor, _) => walk fuel successor
                | none => none
  walk (ids.length + predecessors.length + 1) id

def bindGlobalExternIds (predecessors : List (LeanModels.C.DeclarationId × Option LeanModels.C.DeclarationId))
    (decls : List LeanModels.C.Decl) (ids : IdEnv) : ExecM IdEnv :=
  match decls with
  | [] => pure ids
  | d :: ds =>
      match d with
      | .var (some id) _ _ (some "extern") _ _ _ _ _ _ .. =>
          match resolveGlobalPredecessor ids predecessors id with
          | some object => bindGlobalExternIds predecessors ds ((id, object) :: ids)
          | none => refuseUnsupported "extern object has no parser-linked definition"
      | _ => bindGlobalExternIds predecessors ds ids

def setupGlobalsAndIds (fuel : Nat) (lay : Layout)
    (predecessors : List (LeanModels.C.DeclarationId × Option LeanModels.C.DeclarationId))
    (enumIds : List (LeanModels.C.DeclarationId × Int)) :
    List LeanModels.C.Decl → Env → ExecM (Env × IdEnv)
  | decls, acc => do
      let nonExtern := decls.filter fun d => !isFileScopeExtern d
      let result ← setupGlobalsWithIds fuel lay enumIds nonExtern acc []
      let ids ← bindGlobalExternIds predecessors decls result.2
      pure (result.1, ids)

/-! Block-scope `static` objects have file lifetime (§6.2.4p3), so they are
created once before `main` and entered in the declaration-identity map that
every function frame inherits.  `declare` then only binds the local spelling
to that existing object on each invocation. -/
def staticDecls (envl : Envelope) : List LeanModels.C.Decl :=
  (allDecls envl).filter fun d => match d with
    | .var _ _ _ (some "static") _ _ _ _ _ .. => true
    | _ => false

def setupStaticsWithIds (fuel : Nat) (lay : Layout) :
    List LeanModels.C.Decl → Env → IdEnv → ExecM (Env × IdEnv)
  | [], acc, ids => pure (acc, ids)
  | d :: ds, acc, ids =>
    match d with
    | .var (some declaration) nm ty _ init _ _ _ structuredType .. => do
        match ids.find? (fun row => row.1 == declaration) with
        | some _ =>
            -- C17 §6.2.4p3: repeated parser views of one declaration
            -- identify one static object and one initialization event.
            setupStaticsWithIds fuel lay ds acc ids
        | none =>
          match lay.sizeAtStructured (some declaration) ty structuredType with
        | none => refuseUnsupported s!"no layout for declared type '{ty}'"
        | some sz => do
            let m ← get
            let (m', o) := match init with
              | none => m.allocZeroedStructured .static_ sz
                  (lay.storageTypeAt (some declaration) ty)
                  (some declaration |>.bind lay.structuredTypeDecl)
              | some _ => m.allocStructured .static_ sz
                  (lay.storageTypeAt (some declaration) ty)
                  (some declaration |>.bind lay.structuredTypeDecl)
            set m'
            let ids' := (declaration, o) :: ids
            match init with
            | none => setupStaticsWithIds fuel lay ds acc ids'
            | some e => do
                initObject fuel ({ env := acc, idEnv := ids', layout := lay } : Ctx).withCompoundInit
                  (Ptr.toObject o) ty e (some declaration |>.bind lay.structuredTypeDecl) declaration
                setupStaticsWithIds fuel lay ds acc ids'
    | .var none _ _ _ _ _ _ _ _ .. => setupStaticsWithIds fuel lay ds acc ids
    | _ => setupStaticsWithIds fuel lay ds acc ids

/-- **THE ORACLE-TESTS-COMPILER SHAPE, re-derived from the ingested AST.**

Membership in the state is written by a human in `tools/c_corpus_fetch.py`
and travels in the pin — but a NAME on a list cannot stop the state from
being used, later and in good faith, to sweep an ordinary model failure out
of the `failed` column. So the driver re-derives the structure around that
exact symbol, and refuses the classification when it is absent:

* the unit CALLS `sym`;
* the unit DEFINES `sym` with a body — the definition the oracle expects a
  builtin to shadow;
* and that body reaches `abort`, which is what makes calling it a failure
  signal rather than an ordinary call.

Two locks, and they fail in different directions: a name a human wrote down
(so the state cannot widen by accident) and a structural fact a machine
checks (so it cannot widen by intent). This is `exitIsAlwaysZero`'s
discipline applied to the other end of the oracle. -/
def hasDeclareCallDefine (envl : Envelope) (sym : String) : Bool :=
  let calls (es : List Expr) (nm : String) : Bool :=
    es.any fun e => match e with
      | .call callee _ _ _ .. => calleeNameOf callee == nm
      | _ => false
  let defn? := envl.unit.functionDefns.find? (·.name == sym)
  match defn? with
  | none => false
  | some f =>
      let body := (f.body.map LeanModels.C.Stmt.substmts).getD []
      calls envl.unit.exprs sym && calls (body.flatMap LeanModels.C.Stmt.ownExprs) "abort"

/-- The pinned Clang 21.1.8 does not implement GCC's `scalar_storage_order`
attribute. These corpus tests contain a record whose parser-native layout has
bit-fields and whose `main` reaches `abort`; the manifest names the compiler
feature while this shape check keeps the classification tied to the ingested
AST instead of to a filename alone. -/
def hasScalarStorageOrderCompilerShape (envl : Envelope) : Bool :=
  let hasBitfieldRecord := (allDecls envl).any fun d => match d with
    | .record _ _ _ _ (some layout) _ _ => layout.fields.any (·.bitfield)
    | _ => false
  let hasAbort := envl.unit.exprs.any fun e => match e with
    | .call callee _ _ _ .. =>
        calleeNameOf callee == "abort" || calleeNameOf callee == "__builtin_abort"
    | _ => false
  hasBitfieldRecord && hasAbort

def hasCppDoorUnsupportedTop (items : List TopLevel) : Bool :=
  items.any fun item => match item with
    | .decl (.unsupported kind text ..) => kind == "LinkageSpecDecl" && !text.startsWith "__builtin_"
    | _ => false

def cppStaticFloatingExpr : Expr → Bool
  | .floatLit .. => true
  | expression =>
      (match expression.structuredType? with
      | some type =>
          match type.unqualified with
          | .cBuiltinKind .float | .cBuiltinKind .double
          | .cBuiltinKind .longDouble => true
          | _ => false
      | none => false) ||
      (match expression with
      | .paren sub .. | .implicitCast _ sub .. | .cast _ sub ..
      | .constExpr _ (some sub) .. | .cppCast _ sub .. =>
          cppStaticFloatingExpr sub
      | _ => false)

/- The static-local admission door asks the shared expression evaluator for
   concrete facts.  This keeps integer conversion, overflow, comparisons and
   conditional selection on the same rules as ordinary execution.  A context
   with no bindings or layout is enough for parser-native constant expressions.
   Anything the evaluator cannot establish remains a loud refusal. -/
def cppStaticIntValue (expression : Expr) : Option Int :=
  match EvalM.verdict Mem.empty (evalExpr { env := [] } expression) with
  | .ok (.int _ value) => some value
  | _ => none

def cppStaticConditionValue (expression : Expr) : Option Bool :=
  (cppStaticIntValue expression).map (· != 0)

def cppStaticDivisionDefined (op : String) (lhs rhs : Expr) : Bool :=
  match cppStaticIntValue lhs, cppStaticIntValue rhs with
  | some left, some right =>
      let ty := lhs.structuredType?.bind intTyOfStructured |>.getD IntTy.int_
      match if op == "/" then divOp ty left right else modOp ty left right with
      | .ok _ => true
      | _ => false
  | _, _ => false

def cppStaticInitConstant : Expr → Bool
  | .intLit .. | .charLit .. | .floatLit .. | .boolLit .. | .nullPtrLit .. => true
  | .paren sub .. | .implicitCast _ sub .. | .cast _ sub .. => cppStaticInitConstant sub
  | .constExpr _ (some sub) .. => cppStaticInitConstant sub
  | .cppCast _ sub .. => cppStaticInitConstant sub
  | .unop op sub .. =>
      ["+", "-", "!", "~"].contains op && cppStaticInitConstant sub
  | .binop op lhs rhs .. =>
      ["+", "-", "*", "/", "%", "&", "|", "^",
        "<", ">", "<=", ">=", "==", "!=", "&&", "||", ","].contains op &&
        (op != "/" ||
          (!cppStaticFloatingExpr lhs && !cppStaticFloatingExpr rhs)) &&
        cppStaticInitConstant lhs && cppStaticInitConstant rhs &&
        (op != "/" && op != "%" || cppStaticDivisionDefined op lhs rhs)
  | .cond condition thenBranch elseBranch .. =>
      cppStaticInitConstant condition &&
        match cppStaticConditionValue condition with
        | some true => cppStaticInitConstant thenBranch
        | some false => cppStaticInitConstant elseBranch
        | none => cppStaticInitConstant thenBranch && cppStaticInitConstant elseBranch
  | _ => false

def hasCppStaticMember (envl : Envelope) : Bool :=
  (allDecls envl).any fun decl => match decl with
    | .record _ _ fields _ _ _ _ => fields.any fun field =>
        match field with
        | .var _ _ _ (some "static") _ .. => true
        | _ => false
    | _ => false

def hasCppDynamicStatic (envl : Envelope) : Bool :=
  let functions := envl.unit.functionDefns ++ envl.definitionRegistry
  let functionBodyDecls := functions.flatMap fun function =>
    (function.body.map stmtDecls).getD []
  (allDecls envl ++ functionBodyDecls).any fun decl => match decl with
    | .var _ _ _ (some "static") (some init) .. => !cppStaticInitConstant init
    | _ => false

def hasCppUnsupportedAttribute (envl : Envelope) : Bool :=
  (envl.unit.functionDefns ++ envl.definitionRegistry).any fun f =>
    envl.language == "cpp" && f.attributes.any fun attr =>
      !(attr.endsWith "AlwaysInlineAttr" || attr.endsWith "NoInlineAttr" ||
        attr.endsWith "ColdAttr" || attr.endsWith "NoReturnAttr")

def cppReferenceType : LeanModels.Clang.QualType → Bool
  | type => match type.unqualified with
      | .lvalueReference _ | .rvalueReference _ => true
      | _ => false

def cppReferenceDecl : Decl → Bool
  | .param _ _ _ _ _ structuredType => structuredType.any cppReferenceType
  | .var _ _ _ _ _ _ _ _ structuredType .. => structuredType.any cppReferenceType
  | _ => false

def cppReferenceReturnFunction (function : FunctionDefn) : Bool :=
  match function.structuredType with
  | some (.function result _ _) => cppReferenceType result
  | _ => false

private def cppScalarUpdateOperand : Expr → Bool
  | .paren sub .. => cppScalarUpdateOperand sub
  | .declRef (some _) _ kind _ _ (some (.cBuiltinKind type)) =>
      (kind == "VarDecl" || kind == "ParmVarDecl") &&
        (type == .int || type == .unsignedInt)
  | _ => false

private def cppScalarCompoundOperand : Expr → Bool
  | .paren sub .. => cppScalarCompoundOperand sub
  | .declRef (some _) _ kind _ _ (some (.cBuiltinKind type)) =>
      (kind == "VarDecl" || kind == "ParmVarDecl") &&
        (type == .int || type == .unsignedInt)
  | _ => false

private def cppCallCalleeHead : Expr → Expr
  | .implicitCast _ sub .. => cppCallCalleeHead sub
  | .paren sub .. => cppCallCalleeHead sub
  | expression => expression

private def cppDirectCallSupported (callee : Expr) : Bool :=
  match cppCallCalleeHead callee with
  | .declRef (some _) _ kind .. => kind == "FunctionDecl"
  | _ => false

private def cppDirectCallName (callee : Expr) : Option String :=
  match cppCallCalleeHead callee with
  | .declRef (some _) name kind .. =>
      if kind == "FunctionDecl" then some name else none
  | _ => none

private def cppIntegralType : LeanModels.Clang.QualType → Bool
  | .qualified _ _ base | .restrictQualified base => cppIntegralType base
  | .cBuiltinKind kind =>
      match kind with
      | .bool | .char | .signedChar | .unsignedChar | .short | .unsignedShort
      | .int | .unsignedInt | .long | .unsignedLong | .longLong
      | .unsignedLongLong | .wchar | .int128 | .uint128 => true
      | .float | .double | .longDouble => false
  | .builtin _ => true
  | _ => false

private def cppVolatileType : LeanModels.Clang.QualType → Bool
  | .qualified _ isVolatile _ => isVolatile
  | .restrictQualified base => cppVolatileType base
  | .lvalueReference referent | .rvalueReference referent => cppVolatileType referent
  | _ => false

/-! C++23 [expr.sub] retains an array-element assignment as an ordinary
`BinaryOperator` whose left child is an `ArraySubscriptExpr`.  The shared C
evaluator already evaluates that parser node through `evalLValue`, `indexAddr`
and `storeAtCtx`.  The C++ door admits only the parser evidence needed for
that route here.  In particular, the base must be an actual array object
followed by clang's `ArrayToPointerDecay`, and both the index and right hand
side must carry integral parser types.  Pointer bases and non-integral values
remain explicit refusals until their C++ rules are added.
-/
private def cppArrayElementType (base : Expr) : Option LeanModels.Clang.QualType :=
  match base with
  | .implicitCast cast sub .. =>
      if cast == "ArrayToPointerDecay" then
        (sub.structuredType?).bind fun type =>
          match type.unqualified with
          | .array element (some _) => some element
          | _ => none
      else none
  | _ =>
      (base.structuredType?).bind fun type =>
        match type.unqualified with
        | .array element (some _) => some element
        | _ => none

/- C++ volatile access is a property of the lvalue designated by the
   parser node.  The outer expression type is not sufficient for an array
   subscript, whose element qualifier is retained on the decayed array base.
   Keep this one parser-native check ahead of the specialized assignment
   doors so fields, elements, direct objects and dereferences share the same
   refusal boundary. -/
private def cppVolatileLValue : Expr → Bool
  | .member _ _ _ _ _ _ _ (some fieldType) => cppVolatileType fieldType
  | .index base _ _ _ structuredType =>
      (cppArrayElementType base).any cppVolatileType || structuredType.any cppVolatileType
  | .unop "*" _ _ _ _ structuredType => structuredType.any cppVolatileType
  | .paren sub _ _ structuredType
  | .implicitCast _ sub _ _ structuredType
  | .cast _ sub _ _ structuredType
  | .exprWithCleanups sub _ _ structuredType
  | .materializeTemporary sub _ _ structuredType =>
      cppVolatileLValue sub || structuredType.any cppVolatileType
  | expression => expression.structuredType?.any cppVolatileType

/- Reference initializers retain the parser declaration identity of their
   named lvalue under the ordinary conversion wrappers.  Follow that identity
   into the declaration tree so storage and qualifiers come from Clang's
   declaration, never from a spelling or an inferred type. -/
private def cppReferenceTargetId : Expr → Option DeclarationId
  | .declRef (some id) .. => some id
  | .paren sub .. | .implicitCast _ sub .. | .cast _ sub ..
  | .exprWithCleanups sub .. | .materializeTemporary sub .. =>
      cppReferenceTargetId sub
  | _ => none

private def cppReferenceTargetReason (envl : Envelope) (init : Expr) : Option String :=
  match cppReferenceTargetId init with
  | none => some "C++ reference initializer target identity is not converted"
  | some targetId =>
      let declarations :=
        allDecls envl ++
          (envl.unit.functionDefns ++ envl.definitionRegistry).flatMap (·.params)
      match declarations.find? (fun declaration => match declaration with
        | .var (some id) .. => id == targetId
        | .param (some id) .. => id == targetId
        | _ => false) with
      | some (.var _ _ _ storage _ _ _ _ structuredType _) =>
          if storage == some "static" then
            some "C++ reference to a static object is not converted"
          else if structuredType.any cppVolatileType then
            some "C++ reference to a volatile object is not converted"
          else none
      | some (.param _ _ _ _ _ structuredType) =>
          if structuredType.any cppVolatileType then
            some "C++ reference to a volatile object is not converted"
          else none
      | some _ => some "C++ reference initializer target is not a variable"
      | none => some "C++ reference initializer target declaration is not converted"

/- A computed subscript is admitted only when its parser expression is free of
   calls and side effects.  This is a structural parser walk, so the door does
   not infer purity from source text or from the evaluator. -/
private def cppConstDeclRef : Expr → Bool
  | .declRef _ _ kind _ _ (some type) =>
      (kind == "VarDecl" || kind == "ParmVarDecl") &&
        match type with
        | .qualified true _ _ => true
        | .restrictQualified base =>
            match base with
            | .qualified true _ _ => true
            | _ => false
        | _ => false
  | _ => false

private def cppPureIndex : Expr → Bool
  | .intLit .. | .charLit .. | .boolLit .. | .nullPtrLit .. => true
  | expression@(.declRef ..) => cppConstDeclRef expression
  | .paren sub .. | .implicitCast _ sub .. | .cast _ sub .. => cppPureIndex sub
  | .binop op lhs rhs .. =>
      op != "=" && op != "+=" && op != "-=" && op != "*=" &&
        op != "/=" && op != "%=" && op != "&=" && op != "|=" &&
        op != "^=" && op != "<<=" && op != ">>=" &&
        cppPureIndex lhs && cppPureIndex rhs
  | _ => false

private def cppArrayElementAssignment (lhs rhs : Expr) : Bool :=
  match lhs with
  | .index base idx .. =>
      match cppArrayElementType base, idx.structuredType?, rhs.structuredType? with
      | some element, some indexType, some rhsType =>
          cppIntegralType element && cppIntegralType indexType &&
            cppIntegralType rhsType && cppPureIndex idx
      | _, _, _ => false
  | _ => false

private def cppScalarFunction (function : FunctionDefn) : Bool :=
  match function.structuredType with
  | some (.function result parameters false) =>
      cppIntegralType result && parameters.all cppIntegralType
  | _ => false

private def cppResolvedCallable? (functions : List FunctionDefn)
    (declaration : DeclarationId) : Option FunctionDefn :=
  LeanModels.C.resolveCallable functions declaration

/-! A first C++ function-pointer call slice follows only parser identities.
The pointer object must have one initializer whose node is the function
decay (or address-of) of a defined, non-variadic scalar function.  This is a
door predicate, so it deliberately admits only literal integral arguments and
rejects mutation, address escape, incompatible casts, null values and member
function pointers.  The evaluator's existing indirect `.funPtr` call route
then performs the call itself. -/
private def cppFunctionPointerType (type : LeanModels.Clang.QualType) :
    Option (LeanModels.Clang.QualType × List LeanModels.Clang.QualType) :=
  match type.unqualified with
  | .pointer pointee =>
      match pointee.unqualified with
      | .function result parameters false => some (result, parameters)
      | _ => none
  | _ => none

private def cppFunctionPointerInitializer : Expr → Option DeclarationId
  | .paren sub .. =>
      cppFunctionPointerInitializer sub
  | .implicitCast cast sub .. =>
      if cast == "FunctionToPointerDecay" || cast == "NoOp" then
        cppFunctionPointerInitializer sub
      else none
  | .cast _ _ .. => none
  | .unop "&" (.declRef (some id) _ kind _ _ ..) .. =>
      if kind == "FunctionDecl" then some id else none
  | .declRef (some id) _ kind _ _ .. =>
      if kind == "FunctionDecl" then some id else none
  | _ => none

private def cppFunctionPointerVariable (envl : Envelope) (variableId : DeclarationId) :
    Option (LeanModels.Clang.QualType × Expr) :=
  (allDecls envl).findSome? fun declaration =>
    match declaration with
    | .var (some id) _ _ storage (some initializer) _ _ _ structuredType _ =>
        if id == variableId && storage != some "static" then
          structuredType.bind (fun type =>
            (cppFunctionPointerType type).map (fun _ => (type, initializer)))
        else none
    | _ => none

private def cppFunctionPointerIsLocal (functions : List FunctionDefn)
    (variableId : DeclarationId) : Bool :=
  functions.any fun function =>
    function.body.any fun body =>
      (stmtDecls body).any fun declaration =>
        match declaration with
        | .var (some id) .. => id == variableId
        | _ => false

private def cppFunctionPointerInvalidUse (body : Stmt) (variableId : DeclarationId) : Bool :=
  (body.substmts.flatMap Stmt.ownExprs).any fun expression =>
    (expression.subexprs false).any fun node =>
      match node with
      | .binop op lhs .. | .compoundAssign op lhs .. =>
          (op == "=" || op.endsWith "=") && directDeclId lhs == some variableId
      | .unop op operand .. =>
          (op == "&" || op == "++" || op == "--") && directDeclId operand == some variableId
      | .call _ arguments .. => arguments.any fun argument =>
          directDeclId argument == some variableId
      | _ => false

private def cppFunctionPointerInvalidUseFromFunctions
    (functions : List FunctionDefn) (variableId : DeclarationId) : Bool :=
  functions.any fun function =>
    match function.body with
    | some body => cppFunctionPointerInvalidUse body variableId
    | none => false

private def cppDirectFunctionAllowed (functions : List FunctionDefn) (callee : Expr) : Bool :=
  match cppCallCalleeHead callee with
  | .declRef (some declaration) _ "FunctionDecl" .. =>
      (cppResolvedCallable? functions declaration).any cppScalarFunction
  | _ => false

private def cppNonBoolIntegralType (type : LeanModels.Clang.QualType) : Bool :=
  match type.unqualified with
  | .builtin LeanModels.Cpp.CppIntType.boolean
  | .cBuiltinKind .bool => false
  | _ => cppIntegralType type

private def cppEnumToIntegralCast (sub : Expr) (target : Option LeanModels.Clang.QualType) : Bool :=
  let sourceEnum := (sub.structuredType?).any fun type =>
    match type.unqualified with
    | .enumeration _ | .enumerationWithUnderlying _ _ => true
    | _ => false
  sourceEnum && target.any (fun type => cppIntegralType type.unqualified)

private def cppCastSourceType : Expr → Option LeanModels.Clang.QualType
  | .implicitCast _ sub .. => cppCastSourceType sub |>.orElse (fun _ => sub.structuredType?)
  | expr => expr.structuredType?

private def cppCastHasBooleanSource (sub : Expr) : Bool :=
  (sub.subexprs true).any fun expr =>
    (expr.structuredType?).any fun type =>
      match type.unqualified with
      | .builtin LeanModels.Cpp.CppIntType.boolean | .cBuiltinKind .bool => true
      | _ => false

private def cppIntegralToIntegralCast (sub : Expr)
    (target : Option LeanModels.Clang.QualType) : Bool :=
  match cppCastSourceType sub, target with
  | some source, some destination =>
      !cppCastHasBooleanSource sub &&
        cppNonBoolIntegralType source && cppNonBoolIntegralType destination
  | _, _ => false

/- C++23 [expr.static.cast] and the evaluator's `IntegralCast`,
`IntegralToBoolean` and `NoOp` arms are the only cast paths admitted for a
literal function-pointer argument.  Keep this structural test beside the
argument walker so a cast is admitted only when the evaluator has the same
parser evidence for it. -/
private def cppEvaluatorIntegralCast (cast : String) (sub : Expr)
    (target : Option LeanModels.Clang.QualType) : Bool :=
  if cast == "IntegralCast" then
    cppIntegralToIntegralCast sub target
  else if cast == "IntegralToBoolean" then
    target.any fun type => match type.unqualified with
      | .builtin LeanModels.Cpp.CppIntType.boolean | .cBuiltinKind .bool => true
      | _ => false
  else if cast == "NoOp" then
    target.any cppIntegralType
  else false

private def cppEvaluatorCppCast (sub : Expr)
    (target : Option LeanModels.Clang.QualType) : Bool :=
  cppIntegralToIntegralCast sub target || cppEnumToIntegralCast sub target

private def cppFunctionPointerLiteralArg : Expr → Bool
  | .intLit _ _ _ structuredType
  | .charLit _ _ _ structuredType
  | .boolLit _ _ _ structuredType => structuredType.any cppIntegralType
  | .paren sub .. =>
      cppFunctionPointerLiteralArg sub
  | .implicitCast cast sub _ _ structuredType
  | .cast cast sub _ _ structuredType =>
      cppFunctionPointerLiteralArg sub &&
        cppEvaluatorIntegralCast cast sub structuredType
  | .cppCast _ sub _ _ structuredType _ =>
      cppFunctionPointerLiteralArg sub && cppEvaluatorCppCast sub structuredType
  | _ => false

private def cppFunctionPointerCallSupported (envl : Envelope)
    (functions : List FunctionDefn) (callee : Expr) (args : List Expr) : Bool :=
  let head := cppCallCalleeHead callee
  let variableId? := match head with
    | .declRef (some id) _ "VarDecl" .. => some id
    | .unop "*" operand .. =>
        match cppCallCalleeHead operand with
        | .declRef (some id) _ "VarDecl" .. => some id
        | _ => none
    | _ => none
  match variableId?, args with
  | some variableId, [argument] =>
      if !cppFunctionPointerIsLocal functions variableId then false
      else match cppFunctionPointerVariable envl variableId with
      | none => false
      | some (pointerType, initializer) =>
          cppFunctionPointerLiteralArg argument &&
          match cppFunctionPointerType pointerType, cppFunctionPointerInitializer initializer with
          | some (result, parameters), some targetId =>
              match cppResolvedCallable? functions targetId with
              | some function =>
                  cppScalarFunction function &&
                    function.structuredType.any (fun type =>
                      type.unqualified == .function result parameters false) &&
                    !cppFunctionPointerInvalidUseFromFunctions functions variableId
              | none => false
          | _, _ => false
  | _, _ => false

/-! C++23 [expr.call] and [class.mfct.non.static] admit this narrow member-call
 door only when Clang has retained the receiver, selected declaration identity,
 and exact one-`int` parameter profile. -/
private def cppExactIntType : LeanModels.Clang.QualType → Bool
  | .qualified _ _ base | .restrictQualified base => cppExactIntType base
  | .builtin LeanModels.Cpp.CppIntType.int => true
  | .cBuiltinKind .int => true
  | _ => false

private def cppEnumType : LeanModels.Clang.QualType → Bool
  | .qualified _ _ base | .restrictQualified base => cppEnumType base
  | .enumeration _ | .enumerationWithUnderlying _ _ => true
  | _ => false

private def cppPointerObjectReceiver : Expr → Bool
  | .paren sub .. => cppPointerObjectReceiver sub
  | .implicitCast cast sub _ _ _ =>
      if cast == "NoOp" || cast == "LValueToRValue" then cppPointerObjectReceiver sub else false
  | .cast cast sub _ _ _ =>
      if cast == "NoOp" || cast == "LValueToRValue" then cppPointerObjectReceiver sub else false
  | expression => (expression.structuredType?).any fun type =>
      match type.unqualified with
      | .pointer pointee => match pointee.unqualified with
          | .record _ => true
          | _ => false
      | _ => false

private def cppObjectReceiver : Expr → Bool
  | .paren sub .. => cppObjectReceiver sub
  | .implicitCast cast sub _ _ _ => if cast == "NoOp" then cppObjectReceiver sub else false
  | .cast cast sub _ _ _ => if cast == "NoOp" then cppObjectReceiver sub else false
  | expression => (expression.structuredType?).any fun type => match type.unqualified with | .record _ => true | _ => false

private def cppThisReceiver : Expr → Bool
  | .paren sub .. => cppThisReceiver sub
  | .implicitCast cast sub _ _ _ => if cast == "NoOp" then cppThisReceiver sub else false
  | .cast cast sub _ _ _ => if cast == "NoOp" then cppThisReceiver sub else false
  | .thisExpr _ _ (some type) =>
      match type.unqualified with
      | .pointer pointee => match pointee.unqualified with
          | .record _ => true
          | _ => false
      | _ => false
  | _ => false

/- C++23 [expr.ass] admits a direct assignment to a scalar data member through
   the shared C lvalue/store route.  This predicate only recognizes parser
   evidence.  Record identity, checked layout, and the declared field are
   validated by the recursive door below. -/
private def cppFieldAssignment (lhs rhs : Expr) : Bool :=
  match lhs with
  | .member base field arrow _ _ (some _) (some _) (some fieldType) =>
      ((!arrow && cppObjectReceiver base) || (arrow && cppThisReceiver base)) &&
        !field.isEmpty &&
        (cppIntegralType fieldType || cppEnumType fieldType) &&
        rhs.structuredType?.any (fun type =>
          if cppEnumType fieldType then type.unqualified == fieldType.unqualified
          else cppIntegralType type) &&
        match fieldType with
        | .qualified true _ _ => false
        | .restrictQualified (.qualified true _ _) => false
        | _ => true
  | _ => false

private def cppMemberFunctionProfile (function : FunctionDefn) : Bool :=
  function.method && !function.variadic && function.params.length == 1 &&
    (function.params.all fun parameter => match parameter with | .param _ _ _ _ _ structuredType => structuredType.any cppExactIntType | _ => false) &&
    (match function.structuredType with | some (.function result [parameter] false) => cppExactIntType result && cppExactIntType parameter | _ => false)

private def cppIntegerMemberSetterProfile (function : FunctionDefn) : Bool :=
  function.method && !function.variadic && function.params.length == 1 &&
    (function.params.all fun parameter => match parameter with
      | .param _ _ _ _ _ structuredType => structuredType.any cppExactIntType
      | _ => false) &&
    (match function.structuredType with
    | some (.function result [parameter] false) =>
        result.unqualified == .void && cppExactIntType parameter
    | _ => false)

private def cppEnumMemberSetterProfile (function : FunctionDefn) : Bool :=
  function.method && !function.variadic && function.params.length == 1 &&
    (function.params.all fun parameter => match parameter with
      | .param _ _ _ _ _ structuredType => structuredType.any cppEnumType
      | _ => false) &&
    (match function.structuredType with
    | some (.function result [parameter] false) =>
        result.unqualified == .void && cppEnumType parameter
    | _ => false)

private def cppZeroArgMemberFunctionProfile (function : FunctionDefn) : Bool :=
  function.method && !function.variadic && function.params.isEmpty &&
    (match function.structuredType with
    | some (.function result [] false) => cppExactIntType result
    | _ => false)

private def cppDirectIntegerMemberCall (functions : List FunctionDefn) (callee : Expr) (args : List Expr) : Bool :=
  match callee with
  | .member base _ arrow _ _ (some memberId) _ _ =>
      if arrow || !cppObjectReceiver base then false
      else match args with
        | [argument] => match argument with
            | .intLit .. => argument.structuredType?.any cppExactIntType &&
                (cppResolvedCallable? functions memberId).any cppMemberFunctionProfile
            | _ => false
        | _ => false
  | _ => false

private def cppDirectIntegerMemberSetter (functions : List FunctionDefn) (callee : Expr)
    (args : List Expr) : Bool :=
  match callee with
  | .member base _ arrow _ _ (some memberId) _ _ =>
      if arrow || !cppObjectReceiver base then false
      else match args with
        | [argument] => match argument with
            | .intLit .. => argument.structuredType?.any cppExactIntType &&
                (cppResolvedCallable? functions memberId).any cppIntegerMemberSetterProfile
            | _ => false
        | _ => false
  | _ => false

private def cppDirectEnumMemberSetter (functions : List FunctionDefn) (callee : Expr)
    (args : List Expr) : Bool :=
  match callee with
  | .member base _ arrow _ _ (some memberId) _ _ =>
      if !arrow || !cppPointerObjectReceiver base then false
      else match args with
        | [argument] => match argument with
            | .declRef (some _) _ "EnumConstantDecl" _ _ (some structuredType) =>
                cppEnumType structuredType &&
                  (cppResolvedCallable? functions memberId).any cppEnumMemberSetterProfile
            | _ => false
        | _ => false
  | _ => false

private def cppDirectZeroArgMemberCall (functions : List FunctionDefn) (callee : Expr)
    (args : List Expr) : Bool :=
  match callee with
  | .member base _ arrow _ _ (some memberId) _ _ =>
      if arrow || !cppObjectReceiver base || !args.isEmpty then false
      else (cppResolvedCallable? functions memberId).any cppZeroArgMemberFunctionProfile
  | _ => false

private def cppOperatorMemberCallee (callee receiver : Expr) : Option Expr :=
  match calleeId callee, calleeName callee with
  | some memberId, some name =>
      some (.member receiver name false callee.ty callee.span (some memberId) none
        receiver.structuredType?)
  | _, _ => none

private def cppOperatorSequencingUnsupported (operator : String) : Bool :=
  operator == "operator()" || operator == "operator=" || operator == "operator+=" || operator == "operator-=" ||
  operator == "operator*=" || operator == "operator/=" || operator == "operator%=" ||
  operator == "operator^=" || operator == "operator&=" || operator == "operator|=" ||
  operator == "operator<<=" || operator == "operator>>=" ||
  operator == "operator<<" || operator == "operator>>" || operator == "operator[]"

private def cppOperatorCallReason (directFunctions : List FunctionDefn)
    (operator : String) (callee receiver : Expr) (args : List Expr) : Option String :=
  if cppOperatorSequencingUnsupported operator then
    some s!"C++ overloaded operator '{operator}' has operator-specific sequencing"
  else if calleeIsMethod callee then
    match cppOperatorMemberCallee callee receiver with
    | some memberCallee =>
        if cppDirectIntegerMemberCall directFunctions memberCallee args then none
        else some "C++ member call has no sequencing rule"
    | none => some "C++ overloaded operator lacks parser-native declaration identity"
  else if cppDirectCallSupported callee &&
      cppDirectFunctionAllowed directFunctions callee then none
  else some "C++ direct call has no C++ call rule"

private def cppDoorLocalExpressionReason (directFunctions : List FunctionDefn) : Expr → Option String
  | .call callee _ .. =>
      if cppDirectCallSupported callee && cppDirectFunctionAllowed directFunctions callee then none
      else some "C++ direct call has no C++ call rule"
  | .memberCall callee args .. =>
      if cppDirectIntegerMemberCall directFunctions callee args ||
          cppDirectZeroArgMemberCall directFunctions callee args ||
          cppDirectIntegerMemberSetter directFunctions callee args ||
          cppDirectEnumMemberSetter directFunctions callee args then none
      else some "C++ member call has no sequencing rule"
  | .operatorCall operator callee receiver args .. =>
      cppOperatorCallReason directFunctions operator callee receiver args
  | .construct .. => none
  | .defaultInit .. => some "C++ default member initialization is not converted"
  | .cppCast _ sub _ _ structured _ =>
      if cppEvaluatorCppCast sub structured then none
      else some "C++ static or functional cast is not converted"
  | .typeTrait .. => some "C++ type-trait semantics are not converted"
  | .cast _ _ _ _ (some type) .. =>
      match type.unqualified with
      | .enumeration _ | .enumerationWithUnderlying _ _ =>
          some "C++ cast to enumeration lacks range semantics"
      | _ => none
  | .binop op lhs rhs _ _ .. =>
      if op == "=" then
        if cppVolatileLValue lhs then
          some "C++ volatile lvalue semantics are not converted"
        else if cppArrayElementAssignment lhs rhs || cppFieldAssignment lhs rhs then none
        else some "C++ assignment or shift semantics are not converted"
      else if op == "<<" || op == ">>" then
        some "C++ assignment or shift semantics are not converted"
      else none
  | .compoundAssign op lhs _ .. =>
      if cppVolatileLValue lhs then
        some "C++ volatile lvalue semantics are not converted"
      else if cppScalarCompoundOperand lhs &&
          ["+=", "-=", "*=", "/=", "%=", "&=", "|=", "^="].contains op then none
      else some "C++ compound assignment semantics are not converted"
  | .unop op operand _ _ _ .. =>
      if cppVolatileLValue operand then
        some "C++ volatile lvalue semantics are not converted"
      else if (op == "++" || op == "--") && !cppScalarUpdateOperand operand then
        some "C++ increment semantics are not converted"
      else none
  | .unsupported kind _ _ => some s!"C++ expression node '{kind}' is not converted"
  | expression =>
      if cppVolatileLValue expression then
        some "C++ volatile lvalue semantics are not converted"
      else none

/-! The local check above is one-node wide.  This recursive admission walk
follows every child in the parser tree and handles the one C++ cycle,
construction dispatch into a constructor body, with an explicit fuel bound. -/
private def cppRecordDecl? (envl : Envelope) (owner : DeclarationId) : Option Decl :=
  (allDecls envl).find? fun declaration => match declaration with
    | .record (some id) _ _ _ _ _ _ => id == owner
    | _ => false

private def cppFieldAssignmentReason (envl : Envelope) (lhs rhs : Expr) : Option String :=
  match lhs with
  | .member base _ arrow _ _ (some memberId) (some recordId) (some fieldType) =>
      if arrow && !cppThisReceiver base then
        some "C++ field assignment through a pointer is not converted"
      else if !arrow && !cppObjectReceiver base then
        some "C++ field assignment receiver is not an object lvalue"
      else if !cppIntegralType fieldType && !cppEnumType fieldType then
        some "C++ field assignment requires integral or enum parser types"
      else if cppEnumType fieldType &&
          !rhs.structuredType?.any (fun type => type.unqualified == fieldType.unqualified) then
        some "C++ enum field assignment requires matching parser enum types"
      else if !cppEnumType fieldType && !rhs.structuredType?.any cppIntegralType then
        some "C++ field assignment requires integral parser types"
      else match cppRecordDecl? envl recordId with
        | some (.record _ _ fields bases (some layout) _ _) =>
            if !bases.isEmpty then some "C++ field assignment with base subobjects is not converted"
            else if layout.tagKind == "union" then some "C++ field assignment to a union is not converted"
            else if (checkedRecordLayout? fields layout).isNone then
              some "C++ field assignment record layout is not checked"
            else match fields.find? (fun declaration => match declaration with
              | .field _ _ bits (some fieldId) (some owner) _ _ =>
                  fieldId == memberId && owner == recordId && bits.isNone
              | _ => false) with
              | some _ => none
              | none => some "C++ field assignment field identity or bit-field shape is not converted"
        | some (.record ..) => some "C++ field assignment record layout is not observed"
        | _ => some "C++ field assignment owner is not a record declaration"
  | _ => some "C++ field assignment lacks parser-native member identity"

private def cppConstructorCandidates (functions : List FunctionDefn)
    (owner : DeclarationId) (ctorType : String) : List FunctionDefn :=
  functions.filter fun function =>
    function.constructor && function.owner == some owner && function.ty == ctorType

private def cppRecordTypeId : LeanModels.Clang.QualType → Option DeclarationId
  | .qualified _ _ base | .restrictQualified base => cppRecordTypeId base
  | .record handle => some ({ value := handle.value } : DeclarationId)
  | _ => none

private def cppCopyParamFor (owner : DeclarationId) : Decl → Bool
  | .param _ _ _ _ _ (some type) =>
      match type.unqualified with
      | .lvalueReference referent | .rvalueReference referent =>
          (cppRecordTypeId referent).any (· == owner)
      | _ => false
  | _ => false

private def cppHasUserCopyConstructor (functions : List FunctionDefn)
    (owner : DeclarationId) : Bool :=
  functions.any fun function =>
    function.constructor && function.owner == some owner && function.params.length == 1 &&
      function.params.any (cppCopyParamFor owner)

private def cppImplicitCopyChildrenReason : Nat → Envelope → List FunctionDefn →
    DeclarationId → Option String
  | 0, _, _, _ => some "C++ recursive admission check exhausted"
  | fuel + 1, envl, functions, owner =>
      match cppRecordDecl? envl owner with
      | some (.record _ _ fields bases _ _ _) =>
          if !bases.isEmpty then
            some "C++ base-subobject copy construction is not converted"
          else fields.findSome? fun declaration => match declaration with
            | .field _ _ _ _ _ _ (some type) =>
                match cppRecordTypeId type with
                | some child =>
                    if cppHasUserCopyConstructor functions child then
                      some "C++ implicit copy has a nontrivial member copy constructor"
                    else cppImplicitCopyChildrenReason fuel envl functions child
                | none => none
            | _ => none
      | _ => some "C++ constructor owner is not a record declaration"

mutual
  private def cppRecursiveExprReason : Nat → Envelope → List FunctionDefn → Expr → Option String
    | 0, _, _, _ => some "C++ recursive admission check exhausted"
    | fuel + 1, envl, functions, expression =>
        let localReason := match expression with
          | .call callee args .. =>
              if cppDirectCallSupported callee && cppDirectFunctionAllowed functions callee then none
              else if cppFunctionPointerCallSupported envl functions callee args then none
              else some "C++ direct call has no C++ call rule"
          | _ => cppDoorLocalExpressionReason functions expression
        match localReason with
        | some reason => some reason
        | none =>
            match expression with
            | .binop op lhs rhs _ _ .. =>
                if op == "=" && cppFieldAssignment lhs rhs then
                  match cppFieldAssignmentReason envl lhs rhs with
                  | some reason => some reason
                  | none => cppRecursiveExprList fuel envl functions (List.drop 1 (expression.subexprs true))
                else
                  cppRecursiveExprList fuel envl functions (List.drop 1 (expression.subexprs true))
            | .construct args ctorType _ _ structured =>
                let owner? := structured.bind fun type =>
                  match type.unqualified with
                  | .record handle => some ({ value := handle.value } : DeclarationId)
                  | _ => none
                match owner? with
                | none => some "C++ constructor lacks record identity"
                | some owner =>
                    match cppRecordDecl? envl owner with
                    | some (.record _ _ fields bases (some layout) _ _) =>
                        if !bases.isEmpty then
                          some "C++ base-subobject construction is not converted"
                        else if (checkedRecordLayout? fields layout).isNone then
                          some "C++ constructor record layout is not checked"
                        else
                          match cppConstructorCandidates functions owner ctorType with
                          | [constructor] =>
                              match cppRecursiveExprList fuel envl functions args with
                              | some reason => some reason
                              | none =>
                                  match cppRecursiveDeclList fuel envl functions constructor.params with
                                  | some reason => some reason
                                  | none =>
                                      match cppRecursiveInitializerList fuel envl functions fields
                                          constructor.ctorInitializers with
                                      | some reason => some reason
                                      | none =>
                                          match constructor.body with
                                          | some body => cppRecursiveStmtReason fuel envl functions body
                                          | none => some "C++ constructor has no body"
                          | [] =>
                              /- No parser constructor means the standard's
                                 implicitly-defined copy/aggregate path.  The
                                 initializer semantics validates the source
                                 object and performs memberwise recursion. -/
                              match cppImplicitCopyChildrenReason fuel envl functions owner with
                              | some reason => some reason
                              | none => cppRecursiveExprList fuel envl functions args
                          | _ => some "C++ constructor identity is ambiguous"
                    | some (.record ..) => some "C++ constructor record layout is not observed"
                    | _ => some "C++ constructor owner is not a record declaration"
            | .genericSelection _ _ associations .. =>
                cppRecursiveExprList fuel envl functions (associations.map (·.2))
            | _ => cppRecursiveExprList fuel envl functions (List.drop 1 (expression.subexprs true))

  private def cppRecursiveExprList : Nat → Envelope → List FunctionDefn → List Expr → Option String
    | _, _, _, [] => none
    | fuel, envl, functions, expression :: rest =>
        match cppRecursiveExprReason fuel envl functions expression with
        | some reason => some reason
        | none => cppRecursiveExprList fuel envl functions rest

  private def cppRecursiveInitializerList : Nat → Envelope → List FunctionDefn → List Decl →
      List (String × Expr) → Option String
    | _, _, _, _, [] => none
    | fuel, envl, functions, fields, (field, expression) :: rest =>
        let hasField := fields.any fun declaration => match declaration with
          | .field (some name) _ _ _ _ _ _ => name == field
          | _ => false
        if !hasField then some "C++ construction semantics are not converted"
        else
          match cppRecursiveExprReason fuel envl functions expression with
          | some reason => some reason
          | none => cppRecursiveInitializerList fuel envl functions fields rest

  private def cppRecursiveDeclReason : Nat → Envelope → List FunctionDefn → Decl → Option String
    | 0, _, _, _ => some "C++ recursive admission check exhausted"
    | fuel + 1, envl, functions, declaration =>
        match declaration with
        | .var _ _ _ storage init _ _ _ structuredType _ =>
            let isReference := structuredType.any cppReferenceType
            if isReference then
              if structuredType.any cppVolatileType then
                some "C++ volatile reference binding semantics are not converted"
              else if storage == some "static" then
                some "C++ static reference object semantics are not converted"
              else
                match init with
                | some expression =>
                    match cppReferenceTargetId expression with
                    | some _ => cppReferenceTargetReason envl expression
                    | none => some "C++ reference initializer requires a named lvalue"
                | none => some "C++ reference initializer requires a named lvalue"
            else init.bind (cppRecursiveExprReason fuel envl functions)
        | .param _ _ _ _ _ structuredType =>
            if structuredType.any cppReferenceType then
              some "C++ reference parameter semantics are not converted"
            else if structuredType.any cppIntegralType then none
            else some "C++ constructor parameter type is not converted"
        | .functionProto _ _ _ params _ _ => cppRecursiveDeclList fuel envl functions params
        | .record _ _ fields bases _ _ _ =>
            if !bases.isEmpty then
              some "C++ base-subobject declaration is not converted"
            else cppRecursiveDeclList fuel envl functions fields
        | .enum _ constants _ _ => cppRecursiveDeclList fuel envl functions constants
        | .field _ _ _ _ _ _ structuredType =>
            if structuredType.any cppReferenceType then
              some "C++ reference data member semantics are not converted"
            else none
        | .typedef .. | .enumConst .. | .empty .. => none
        | .unsupported kind _ _ => some s!"C++ declaration node '{kind}' is not converted"

  private def cppRecursiveDeclList : Nat → Envelope → List FunctionDefn → List Decl → Option String
    | _, _, _, [] => none
    | fuel, envl, functions, declaration :: rest =>
        match cppRecursiveDeclReason fuel envl functions declaration with
        | some reason => some reason
        | none => cppRecursiveDeclList fuel envl functions rest

  private def cppRecursiveStmtReason : Nat → Envelope → List FunctionDefn → Stmt → Option String
    | 0, _, _, _ => some "C++ recursive admission check exhausted"
    | fuel + 1, envl, functions, statement =>
        match statement with
        | .compound body _ => cppRecursiveStmtList fuel envl functions body
        | .decl declarations _ => cppRecursiveDeclList fuel envl functions declarations
        | .ifS condition thenS elseS _ =>
            match cppRecursiveExprReason fuel envl functions condition with
            | some reason => some reason
            | none =>
                match cppRecursiveStmtReason fuel envl functions thenS with
                | some reason => some reason
                | none => elseS.bind (cppRecursiveStmtReason fuel envl functions)
        | .forS init condition increment body _ =>
            match init.bind (cppRecursiveStmtReason fuel envl functions) with
            | some reason => some reason
            | none => match condition.bind (cppRecursiveExprReason fuel envl functions) with
                | some reason => some reason
                | none => match increment.bind (cppRecursiveExprReason fuel envl functions) with
                    | some reason => some reason
                    | none => cppRecursiveStmtReason fuel envl functions body
        | .whileS condition body _ =>
            match cppRecursiveExprReason fuel envl functions condition with
            | some reason => some reason
            | none => cppRecursiveStmtReason fuel envl functions body
        | .doS body condition _ =>
            match cppRecursiveStmtReason fuel envl functions body with
            | some reason => some reason
            | none => cppRecursiveExprReason fuel envl functions condition
        | .ret value _ => value.bind (cppRecursiveExprReason fuel envl functions)
        | .switchS condition body _ =>
            match cppRecursiveExprReason fuel envl functions condition with
            | some reason => some reason
            | none => cppRecursiveStmtReason fuel envl functions body
        | .caseS value body _ =>
            match cppRecursiveExprReason fuel envl functions value with
            | some reason => some reason
            | none => cppRecursiveStmtReason fuel envl functions body
        | .caseRange lo hi body _ =>
            match cppRecursiveExprReason fuel envl functions lo with
            | some reason => some reason
            | none => match cppRecursiveExprReason fuel envl functions hi with
                | some reason => some reason
                | none => cppRecursiveStmtReason fuel envl functions body
        | .defaultS body _ | .label _ body _ | .attributed _ body _ =>
            cppRecursiveStmtReason fuel envl functions body
        | .expr expression _ => cppRecursiveExprReason fuel envl functions expression
        | .breakS _ | .continueS _ | .nullStmt _ => none
        | .goto _ _ => some "C++ goto semantics are not converted"
        | .unsupported kind _ _ => some s!"C++ statement node '{kind}' is not converted"

  private def cppRecursiveStmtList : Nat → Envelope → List FunctionDefn → List Stmt → Option String
    | _, _, _, [] => none
    | fuel, envl, functions, statement :: rest =>
        match cppRecursiveStmtReason fuel envl functions statement with
        | some reason => some reason
        | none => cppRecursiveStmtList fuel envl functions rest
end

def cppDoorExpressionReason (directFunctions : List FunctionDefn) : Expr → Option String :=
  cppDoorLocalExpressionReason directFunctions

def cppDoorReason (envl : Envelope) : Option String :=
  if envl.language != "cpp" then none
  else
    let functions := envl.unit.functionDefns ++ envl.definitionRegistry
    let bodies := functions.filterMap (·.body)
    match cppRecursiveStmtList 64 envl functions bodies with
    | some reason => some reason
    | none =>
        if functions.any (fun f => f.params.any cppReferenceDecl) then
          some "C++ reference parameter semantics are not converted"
        else if functions.any cppReferenceReturnFunction then
          some "C++ reference return semantics are not converted"
        else if
            envl.unit.fileScopeObjects.any cppReferenceDecl then
          some "C++ reference object semantics are not converted"
        else cppRecursiveDeclList 64 envl functions (envl.unit.fileScopeObjects ++ allDecls envl)

/-- The one execution path shared by the batch scorer and single-file CLI. -/
def runEnvelope (fuel : Nat) (envl : Envelope) : ExecM CVal :=
  let lay := layoutFor envl
  let prog : Program := { fns := [], language := envl.language }
  let prog := { prog with layout := lay }
  let prog := { prog with enumIds := envl.unit.enumBindings }
  let prog := { prog with declPredecessors := declarationPredecessors envl }
  do
    match envl.typeLayouts.find? (fun row => row.unsupportedReason.isSome) with
    | some row => refuseUnsupported (row.unsupportedReason.getD "parser-native layout is not modeled")
    | none => pure ()
    if envl.language == "cpp" && hasCppDoorUnsupportedTop envl.unit.items then
      refuseUnsupported "C++ linkage declaration is not converted"
    if envl.language == "cpp" && hasCppStaticMember envl then
      refuseUnsupported "C++ static data member semantics are not converted"
    if envl.language == "cpp" && hasCppDynamicStatic envl then
      refuseUnsupported "C++ dynamic local static initialization is not converted"
    if envl.language == "cpp" && hasCppUnsupportedAttribute envl then
      refuseUnsupported "C++ declaration attribute is not converted"
    match cppDoorReason envl with
    | some reason => refuseUnsupported reason
    | none => pure ()
    let functions ← match envl.functionDefns with
      | .ok fs => pure fs
      | .error reason => refuseUnsupported reason
    let prog := { prog with fns := functions }
    if envl.unit.functionDefns.any fun f =>
        f.name == "__cyg_profile_func_enter" || f.name == "__cyg_profile_func_exit" then
      refuseUnsupported "function instrumentation is outside the tier"
    let m ← get
    let (m', stdoutObj) := m.allocZeroed .static_ 1 (some "stdout-stream")
    set m'
    let genv ← setupGlobalsAndIds fuel lay (declarationPredecessors envl)
      envl.unit.enumBindings envl.unit.fileScopeObjects []
    let senv ← setupStaticsWithIds fuel lay (staticDecls envl) genv.1 genv.2
    let prog := { prog with globals := senv.1, globalIds := senv.2 }
    callByName fuel { prog with stdoutObj := some stdoutObj } "main" []

/-- Run one ingested test: call its `main` with no arguments, from an
empty memory, and read the outcome.

`abort` and `exit` are caught BY NAME, before the libc slice can turn
them into environment refusals, because both are the exit-status oracle
speaking — `docs/c23-goal.md` §1.2. Neither is modelled and neither ever
will be by widening the slice. -/
def stdoutString : List CByte → String
  | [] => ""
  | .conc b :: rest => String.singleton (Char.ofNat b.toNat) ++ stdoutString rest
  | _ :: rest => stdoutString rest

def scoreEnvelope (fuel : Nat) (envl : Envelope)
    (oracleSym : Option String) (oracleWhy : String)
    (expectedStdout : Option String := none) : Verdict :=
  let outcome := ExecM.run Mem.empty (runEnvelope fuel envl)
  match outcome with
  | .ok (.ok value, mem) =>
      if expectedStdout.isSome && stdoutString mem.stdout != expectedStdout.getD "" then
        .failed
      else match value with
        | .int _ 0 | .undef => .passed
        | .int _ _ | .float32 _ | .float64 _ | .ptr _ | .ptrInt _ | .funPtr _ | .aggregate _ _ => .failed
  | .ok (.error .aborted, _) =>
      match oracleSym with
      | some sym =>
          if sym == "scalar_storage_order" then
            if hasScalarStorageOrderCompilerShape envl then
              .oracleTestsCompiler oracleWhy
            else .failed
          else if hasDeclareCallDefine envl sym then .oracleTestsCompiler oracleWhy
          else .failed
      | none => .failed
  | .ok (.error (.libc "abort"), _) =>
      match oracleSym with
      | some sym =>
          if sym == "scalar_storage_order" then
            if hasScalarStorageOrderCompilerShape envl then
              .oracleTestsCompiler oracleWhy
            else .failed
          else if hasDeclareCallDefine envl sym then .oracleTestsCompiler oracleWhy
          else .failed
      | none => .failed
  | .ok (.error (.libc "exit"), _) =>
      if exitIsAlwaysZero envl then .passedViaExit
      else .refusedLibc "exit (an argument is not a literal 0 — which exit was reached is unknown)"
  | .ok (.error (.libc n), _) => .refusedLibc n
  | .ok (.error (.valueUB u), _) => .refusedUB (toString (repr u))
  | .ok (.error (.memUB f), _) => .refusedUB (toString (repr f))
  | .ok (.error (.indeterminateRead ..), _) => .unsupported indeterminateReadMessage
  | .error (.unsupported _ msg _) => .unsupported msg
  | .error .timeout => .timeout

def singleMain (path : String) (fuel : Nat) : IO UInt32 := do
  let contents ← IO.FS.readFile ⟨path⟩
  match parseEnvelopeString contents with
  | .error reason => IO.eprintln s!"ingestion: {reason}"; return 2
  | .ok envl =>
      let start := max fuel 1
      let limit := max start 65536
      let runOnce (bound : Nat) : IO (Option UInt32) := do
        match ExecM.run Mem.empty (runEnvelope bound envl) with
        | .ok (.ok (.int _ value), mem) =>
            IO.print (stdoutString mem.stdout); IO.println s!"ok\t{value}"; return some 0
        | .ok (.ok .undef, mem) =>
            IO.print (stdoutString mem.stdout); IO.println "ok\t0"; return some 0
        | .ok (.ok value, mem) =>
            IO.print (stdoutString mem.stdout); IO.println s!"ok\t{repr value}"; return some 0
        | .ok (.error .aborted, _) =>
            IO.eprintln "aborted"; return some 5
        | .ok (.error (.libc "exit"), _) =>
            if exitIsAlwaysZero envl then
              IO.println "ok\t0"; return some 0
            else
              IO.eprintln "refused\tLeanModels.C.C23.Refusal.libc \"exit\""; return some 3
        | .ok (.error (.indeterminateRead ..), _) =>
            IO.eprintln s!"unsupported\t{indeterminateReadMessage}"; return some 3
        | .ok (.error reason, _) =>
            IO.eprintln s!"refused\t{repr reason}"; return some 3
        | .error .timeout => return none
        | .error (.unsupported _ reason _) =>
            IO.eprintln s!"unsupported\t{reason}"; return some 3
      let rec attempt (remaining : Nat) (bound : Nat) : IO UInt32 := do
        match ← runOnce bound with
        | some code => return code
        | none =>
            match remaining with
            | 0 => IO.eprintln s!"TIMEOUT fuel limit {limit}"; return 4
            | rem + 1 =>
                if bound < limit then
                  attempt rem (min limit (bound * 2))
                else
                  IO.eprintln s!"TIMEOUT fuel limit {limit}"; return 4
        termination_by remaining
      attempt 16 start

/-! ## The manifest

`{ "pin": {...}, "tests": [ { "name":…, "status":"parsed"|"rejected"|"absent",
"envelope":…, "why":… } ] }` — produced by `tools/c_corpus_fetch.py`, in
NAME ORDER, and the order is load-bearing: the summary quotes the FIRST
failure, and "first" has to mean something stable. -/

structure Entry where
  name : String
  status : String
  envelope : Option String
  why : String
  /-- The `oracle-tests-compiler` membership, as the PIN records it: the
  symbol the test declare-call-defines, and the citation. `none` for the
  overwhelming majority. See `tools/c_corpus_fetch.py`. -/
  oracleSymbol : Option String
  oracleWhy : String
  expectedStdout : Option String
deriving Inhabited

private def str? (j : Lean.Json) (k : String) : String :=
  (j.getObjValAs? String k).toOption.getD ""

def parseEntry (j : Lean.Json) : Entry :=
  let env := str? j "envelope"
  let otc := (j.getObjVal? "oracle_tests_compiler").toOption
  let sym := (otc.map (str? · "symbol")).getD ""
  let expected := (j.getObjVal? "expected_stdout").toOption.bind (fun v => v.getStr?.toOption)
  { name := str? j "name", status := str? j "status"
    envelope := if env.isEmpty then none else some env
    why := str? j "why"
    oracleSymbol := if sym.isEmpty then none else some sym
    oracleWhy := (otc.map (str? · "citation")).getD ""
    expectedStdout := expected }

def runEntry (fuel : Nat) (e : Entry) : IO Verdict := do
  match e.status, e.envelope with
  | "absent", _ => pure .notFetched
  | "rejected", _ => pure (.notParsed e.why)
  | _, none => pure (.runnerError "manifest says parsed but names no envelope")
  | _, some p =>
      match ← (IO.FS.readFile ⟨p⟩).toBaseIO with
      | .error err => pure (.runnerError s!"cannot read envelope: {toString err}")
      | .ok contents =>
          match parseEnvelopeString contents with
          | .error err => pure (.notIngested err)
          | .ok envl => pure (scoreEnvelope fuel envl e.oracleSymbol e.oracleWhy e.expectedStdout)

/-! ## The summary

**The first failure is printed VERBATIM, in log order.** Not the
lexicographically smallest, not one of a deduplicated set: the first one
the run met. A summary that sorts or uniques its failures answers a
different question from the one a reader asks after a red run, and the
reader cannot tell that it did. -/

def summarise (rows : List (String × Verdict)) : List String := Id.run do
  let mut passed := 0; let mut failed := 0; let mut refUB := 0
  let mut refLibc := 0; let mut unsup := 0; let mut tmo := 0
  let mut notParsed := 0; let mut notIngested := 0
  let mut runnerErr := 0; let mut notFetched := 0; let mut oracleTC := 0
  let mut firstFail : Option (String × Verdict) := none
  for (n, v) in rows do
    match v with
    | .passed | .passedViaExit => passed := passed + 1
    | .oracleTestsCompiler _ => oracleTC := oracleTC + 1
    | .failed =>
        failed := failed + 1
        if firstFail.isNone then firstFail := some (n, v)
    | .refusedUB _ => refUB := refUB + 1
    | .refusedLibc _ => refLibc := refLibc + 1
    | .unsupported _ => unsup := unsup + 1
    | .timeout => tmo := tmo + 1
    | .notParsed _ => notParsed := notParsed + 1
    | .notIngested _ => notIngested := notIngested + 1
    | .runnerError _ => runnerErr := runnerErr + 1
    | .notFetched => notFetched := notFetched + 1
  let total := rows.length
  let scored := passed + failed
  let mut out : List String := []
  out := out ++ [s!"gcc.c-torture {scored}/{total} scored  (passed {passed}, failed {failed})"]
  out := out ++ [s!"  the zeroes, kept apart: refused-unsupported {unsup}, refused-libc {refLibc}, refused-ub {refUB}, oracle-tests-compiler {oracleTC}, timeout {tmo}, not-ingested {notIngested}, not-parsed {notParsed}, runner-error {runnerErr}, not-fetched {notFetched}"]
  match firstFail with
  | none => out := out ++ ["  first failure: none"]
  | some (n, v) =>
      out := out ++ [s!"  FIRST FAILURE (log order, verbatim): {n}  {v.token}  {v.detail}"]
  pure out

def tortureMain (args : List String) : IO UInt32 := do
  match args with
  | ["--single", path] => return ← singleMain path 512
  | ["--single", path, f] => return ← singleMain path (f.toNat?.getD 512)
  | _ => pure ()
  let (onlyName, manifestPath, fuel) : Option String × String × Nat :=
    match args with
    | [p] => (none, p, 64)
    | [p, f] => (none, p, f.toNat?.getD 64)
    | ["--only", name, p] => (some name, p, 64)
    | ["--only", name, p, f] => (some name, p, f.toNat?.getD 64)
    | _ => (none, "", 64)
  if manifestPath.isEmpty then
    IO.eprintln "usage: c-torture-run <manifest.json> [fuel] | --only <name> <manifest.json> [fuel] | --single <envelope.json> [fuel]"
    return 2
  let contents ← IO.FS.readFile ⟨manifestPath⟩
  let j ← IO.ofExcept (Lean.Json.parse contents)
  let tests := (j.getObjValAs? (Array Lean.Json) "tests").toOption.getD #[]
  let mut rows : List (String × Verdict) := []
  for tj in tests do
    let e := parseEntry tj
    if onlyName.isNone || onlyName.getD "" == e.name then
      let v ← runEntry fuel e
      IO.println s!"{e.name}\t{v.token}\t{v.detail}"
      rows := rows ++ [(e.name, v)]
  IO.println "----"
  for l in summarise rows do IO.println l
  return 0

end LeanModels.C.C23.Torture
