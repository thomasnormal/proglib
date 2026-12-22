import LeanModels.C.Ast
import LeanModels.Core.Basic
import Init.Data.Float.Model

deriving instance Repr for Float.Model
deriving instance Repr for Float32.Model

/-!
# §6.2.5 / §6.2.6 / §6.3.1 — values and integer arithmetic — M2 inch 1

Fixed-width integer values and the arithmetic on them, per
`docs/c-semantics-design.md` §1. **This file has no world, no memory and
no interpreter**: it is the value layer alone, so the one decision that
cannot be retrofitted can be landed and gated before anything is built on
it.

**Every rule below cites C23 (N3220) by clause and paragraph, and every
refusal names its Annex J.2 index.** The convention, and the layout law
that puts this file where the standard puts types and conversions, is
`docs/c23-spec-mirror.md`. N3220 is the freely available final working
draft; its numbering is the published standard's, and this repository
paraphrases and cites rather than transcribing.

**Warning to anyone carrying a citation in from C17: §6.5 was
RENUMBERED.** A new §6.5.1 "General" shifts all seventeen operator
subclauses down by one, so division is §6.5.6 (C17 §6.5.5) and shifts are
§6.5.8 (C17 §6.5.7). The full table is `docs/c23-spec-mirror.md` §4.2.

Citations to a SUPERSEDED edition always carry the edition tag
immediately before the section sign (`C17 §x.y.z`), never bare. An
untagged `§` in this namespace is C23 (N3220) by
construction, so a scanner can classify every citation without parsing
the prose around it.

**THE DECISION THIS FILE EXISTS FOR: unsigned WRAPS, signed REFUSES —
and the corpus needs both in adjacent operands.** Measured
(`docs/c-tier-charter.md` §2.2): `mix64` (sunfish.c L191-195) is
`x *= 0xff51afd7ed558ccdULL`, deliberate unsigned wraparound that C
DEFINES, while the same file's 327 overflow-capable signed sites are
undefined at the boundary and must refuse. A model that blurred the two
would be wrong about the corpus's hottest sort key.

The widths below are the ones the ABSTRACT profile
(`docs/c-profile.json`) records — 8 facts, satisfied by both development
hosts and checkable on any third by `harness/c_profile_probe.py --check`.

**They are hand-transcribed literals, and the profile is their CITATION
rather than their SOURCE.** Nothing generated `⟨true, 32⟩` from the JSON,
and until this landing nothing compared the two: `--check` gates a HOST
against the JSON via clang, and never reads a Lean file. That gap is now
closed by `harness/c_profile_probe.py --check-lean`, which parses these
`IntTy` definitions and fails loudly if a width here disagrees with the
profile fact it claims to follow. The claim is still a transcription; it
is simply a CHECKED one.

The stored value is always the MATHEMATICAL integer, in range for its
type. That invariant is what makes "did this overflow?" decidable rather
than conventional, and every rule below re-establishes it.
-/

namespace LeanModels.C.C23

/-! ## §6.2.5 Types -/

/-- A C integer type: signedness and width in bits.

C23 (N3220) §6.2.5p4-p9: the standard signed integer types and their
corresponding unsigned types. This surface carries the pair
(signedness, width) because §6.2.6.2 makes width and signedness the only
things the value rules depend on.

`char`'s signedness is a PROFILE fact — `char_signed`, answering
**`J.3.5(5)`** ("which of `signed char` or `unsigned char` has the same
range, representation and behavior as plain `char`", §6.2.5, §6.3.1.1).
It is depended on because `CLS[(int)p->b[j]]` indexes a 128-entry table
by a board byte. -/
structure IntTy where
  signed : Bool
  bits : Nat
deriving Repr, Inhabited, BEq, DecidableEq

namespace IntTy

/-- The profile's widths (`docs/c-profile.json`: `char_bit_8` answering
**`J.3.5(1)`**, and `int_32`/`long_64` answering **`J.3.14(1)`** — the
values of the `<limits.h>`/`<stdint.h>` macros; C23's J.3.6 has no entry
for integer SIZES at all). The corpus's 10 integer types collapse onto
these. -/
def char_ : IntTy := ⟨true, 8⟩          -- signed on both hosts, and depended on
def uchar : IntTy := ⟨false, 8⟩
/-! `_Bool` has its own rank and range.  It occupies one byte in the
profile's object representation, but its value range is exactly `{0,1}`. -/
def bool_ : IntTy := ⟨false, 1⟩
def short_ : IntTy := ⟨true, 16⟩
def ushort : IntTy := ⟨false, 16⟩
def int_ : IntTy := ⟨true, 32⟩
def uint : IntTy := ⟨false, 32⟩
def long_ : IntTy := ⟨true, 64⟩
def ulong : IntTy := ⟨false, 64⟩
def int128_ : IntTy := ⟨true, 128⟩
def uint128 : IntTy := ⟨false, 128⟩

/-- Integer object extent in bytes on the pinned profile. C23 §6.2.6.2
distinguishes the one value bit of `bool` from its object representation. -/
abbrev storageBytes (t : IntTy) : Nat := max 1 (t.bits / 8)

/-- `2 ^ bits`, the modulus. -/
def modulus (t : IntTy) : Int := (2 : Int) ^ t.bits

/-- C23 §6.2.6.2p2-p3 with §6.2.6.2p6 NOTE 2: a signed type's minimum is
`-2^(N-1)` because **C23 mandates two's complement** — the one place the
`-std=c23` pin is genuinely load-bearing for this file, since C17
permitted sign-magnitude and ones' complement as well. The auditable
trace of the mandate is that C17's J.3 integers list had five entries and
C23's `J.3.6` has four: the deleted one is the sign-representation item.

**This is THE edition-sensitive definition in this file** — 1 of 11 in
the value layer. `docs/family-architecture.md` §1.3 previously nominated
`convert` for that role; `convert` is implementation-defined in every
edition and pinned by the profile, whereas `minVal`'s `-2^(N-1)` is
simply WRONG for two of the three representations C17 permitted. Both
lanes verified the swap against the drafts before propagating it. -/
def minVal (t : IntTy) : Int :=
  if t.signed then -((2 : Int) ^ (t.bits - 1)) else 0

def maxVal (t : IntTy) : Int :=
  if t == bool_ then 1
  else if t.signed then (2 : Int) ^ (t.bits - 1) - 1 else (2 : Int) ^ t.bits - 1

/-- Is `v` representable in `t`? -/
def inRange (t : IntTy) (v : Int) : Bool :=
  t.minVal ≤ v && v ≤ t.maxVal

/-- Reduce into range modulo `2^bits`, two's complement.

C23 §6.3.1.3p2: conversion TO an unsigned type is defined as reduction
modulo `2^N`, and has been since C89. That direction needs no profile
fact and is not in Annex J at all.

The SIGNED direction is a different question and this function is not the
place it is answered — see `convert`. And neither direction is how signed
arithmetic OVERFLOW behaves: that refuses (`close`). -/
def wrap (t : IntTy) (v : Int) : Int :=
  let m := t.modulus
  let r := v % m
  let r := if r < 0 then r + m else r      -- Int.emod can be negative
  if t.signed && r > t.maxVal then r - m else r

end IntTy

/-! ## Undefined behavior, as a named cause -/

/-- The UB classes this layer can raise. Each is a REFUSAL, never a
value, and — per `docs/c-semantics-design.md` §3.1 — **it never
retires: it is the product.**

Every constructor names its **Annex J.2 index**. In C23 J.2 is a NUMBERED
list, entries `(1)`-`(221)`; in C17 and C11 it was unnumbered bullets, so
`J.2(35)` is a citation form this version of the standard made possible.
The index is the checklist coordinate and the clause is where the rule
lives — both are given because Annex J is informative and, in at least
one place, wrong (`docs/c23-spec-mirror.md` §3.3). -/
inductive UB where
  /-- C23 §6.7.7.3: a variably modified bound must be positive. -/
  | nonPositiveVLABound (value : Int)
  /-- **`J.2(35)`**, §6.5.1p5: an exceptional condition occurs during the
  evaluation of an expression — the result is not in the range of
  representable values for its type. (C17 §6.5p5.) -/
  | signedOverflow (op : String) (ty : IntTy) (v : Int)
  /-- **`J.2(41)`**, §6.5.6p6: the second operand of `/` or `%` is zero. -/
  | divideByZero (op : String)
  /-- **`J.2(35)`**, §6.5.1p5 again, reached through §6.5.6p6's remark
  that `INT_MIN / -1` is not representable. A DISTINCT constructor
  because the two arms retire the same way but diagnose differently. -/
  | divideOverflow            -- `INT_MIN / -1`: the quotient is unrepresentable
  /-- **`J.2(16)`**, §6.3.1.4: the integral part of a finite floating
  value cannot be represented by the destination integer type, or the
  source is infinite or NaN. -/
  | floatingToIntegralOutOfRange (ty : IntTy)
  /-- **`J.2(48)`**, §6.5.8p3: shifted by an amount ≥ the width of the
  promoted left operand. -/
  | shiftCountTooLarge (count : Int) (bits : Nat)
  /-- **`J.2(48)`**, §6.5.8p3: shifted by a negative amount. -/
  | shiftCountNegative (count : Int)
  /-- **`J.2(49)`**, §6.5.8p4: `<<` whose promoted left operand has
  signed type and negative value. -/
  | shiftNegativeOperand (v : Int)
  /-- **`J.2(49)`**, §6.5.8p4: `<<` whose result is not representable in
  the promoted signed type. -/
  | shiftOverflow (v : Int) (count : Int) (ty : IntTy)
  /-- C23 §7.16.1.1p2: incompatible type supplied to `va_arg`; the
  normative clause does not have a separate numbered J.2 entry. -/
  | vaArgTypeMismatch (requested actual : String)
deriving Repr, Inhabited, BEq

/-- The result of a value-level operation: an answer, or a loud refusal
with its cause. Total — there is no third outcome at this layer, because
fuel and the world do not exist here. -/
inductive CRes (α : Type) where
  | ok (value : α)
  | ub (cause : UB)
deriving Repr, Inhabited, BEq

namespace CRes

def bind : CRes α → (α → CRes β) → CRes β
  | .ok a, f => f a
  | .ub c, _ => .ub c

theorem bind_eq_match (r : CRes α) (f : α → CRes β) :
    r.bind f = match r with
      | .ok value => f value
      | .ub cause => .ub cause := by
  cases r <;> rfl

theorem bind_assoc (r : CRes α) (f : α → CRes β) (g : β → CRes γ) :
    (r.bind f).bind g = r.bind (fun a => (f a).bind g) := by
  cases r with
  | ub cause => rfl
  | ok value => cases f value <;> rfl

theorem bind_congr {r₁ r₂ : CRes α} {f₁ f₂ : α → CRes β}
    (hr : r₁ = r₂) (hf : ∀ value, f₁ value = f₂ value) :
    r₁.bind f₁ = r₂.bind f₂ := by
  subst r₂
  cases r₁ with
  | ub cause => rfl
  | ok value => exact hf value

def isOk : CRes α → Bool
  | .ok _ => true
  | .ub _ => false

@[simp] theorem isOk_ok (value : α) : (CRes.ok value).isOk = true := by
  rfl

@[simp] theorem isOk_ub (cause : UB) : (CRes.ub cause : CRes α).isOk = false := by
  rfl

@[simp] theorem isOk_bind_ub (cause : UB) (f : α → CRes β) :
    ((CRes.ub cause).bind f).isOk = false := by
  rfl

theorem isOk_bind_ok (value : α) (f : α → CRes β) :
    ((CRes.ok value).bind f).isOk = (f value).isOk := by
  rfl

theorem isOk_bind (r : CRes α) (f : α → CRes β) :
    (r.bind f).isOk = match r with
      | .ok value => (f value).isOk
      | .ub _ => false := by
  cases r <;> rfl

end CRes

/-! ## Values -/

/-! ### §6.2.5p20 — pointer values

A pointer is a VALUE, so it lives here rather than in the memory model.
`docs/c-semantics-design.md` §1.1 always said `CVal` had three
constructors; inch 2 built the object store first and inch 3 is the first
consumer that must actually *produce* a pointer (array-to-pointer decay,
405 sites), so this is where the constructor arrives. -/

/-- The identity of an object. An index into the memory model's store,
but NEVER an address: nothing converts it to an integer, which is what
keeps provenance un-loseable. Measured: the corpus has zero
integer↔pointer casts. -/
abbrev ObjId := Nat

/-- PNVI-ae exposure and placement state. Pointer fragments remain in `CByte`
representations. Later PNVI stages extend this state with recovery evidence. -/
structure PNVIState where
  exposed : List (Int × ObjId) := []
  placements : List (ObjId × Nat) := []
deriving Repr, Inhabited, BEq

/-- A pointer value: which object, how many bytes into it, and (when known)
the exclusive end of the array/subobject provenance range.

C23 §6.3.2.3p3: a null pointer constant converts to a null pointer, which
"is guaranteed to compare unequal to a pointer to any object or
function". Here `obj = none` **IS** the null pointer — not offset 0 of a
distinguished object, so no arithmetic can accidentally reach one. -/
structure Ptr where
  /-- Allocation provenance.  This is the authority used by the memory
  store; it is deliberately separate from the concrete address below. -/
  obj : Option ObjId
  /-- Concrete placement chosen for this allocation.  The evaluator does
  not inspect it yet, so address-independent programs retain their existing
  behaviour; future memory instances may choose any valid non-overlapping
  placement and expose it through pointer-to-integer casts. -/
  address : Nat := 0
  off : Int
  /-- Exclusive byte end of the array or subobject this pointer may walk.
  `none` keeps the old whole-object fallback for pointers whose declaration
  type has no layout entry. -/
  bound : Option Int
deriving Repr, Inhabited, BEq, DecidableEq

namespace Ptr

/-- Rename concrete placements while preserving provenance, offset, and
subobject bounds.  This is the representation-level map used by the S3
address-independence relation. -/
def renameAddress (resolve : ObjId → Nat) (p : Ptr) : Ptr :=
  { p with address := match p.obj with | none => p.address | some o => resolve o }

@[simp] theorem renameAddress_obj (resolve : ObjId → Nat) (p : Ptr) :
    (renameAddress resolve p).obj = p.obj := by
  rfl

@[simp] theorem renameAddress_off (resolve : ObjId → Nat) (p : Ptr) :
    (renameAddress resolve p).off = p.off := by
  rfl

@[simp] theorem renameAddress_bound (resolve : ObjId → Nat) (p : Ptr) :
    (renameAddress resolve p).bound = p.bound := by
  rfl

/-- C23 §6.3.2.3p3: the null pointer. -/
def null : Ptr := ⟨none, 0, 0, none⟩

def isNull (p : Ptr) : Bool := p.obj.isNone
@[simp] theorem isNull_renameAddress (resolve : ObjId → Nat) (p : Ptr) :
    isNull (renameAddress resolve p) = isNull p := by
  simp [isNull]


/-- C23 §6.5.4.2p3 and §6.3.2.1p3 produce the SAME value for an object:
`&x` and the decay of `x` both designate its first byte. One definition
with two spellings, because the standard defines them that way
(§6.5.4.2p3's `&*p == p` identity) and because pretending they differ
would double every lemma about them. -/
def toObjectAt (o : ObjId) (address : Nat) : Ptr := ⟨some o, address, 0, none⟩

/-- Compatibility constructor for the current deterministic placement.
The memory interface also provides `toObjectAt` for an explicit address
choice; no semantics relies on object ids being addresses. -/
def toObject (o : ObjId) : Ptr := toObjectAt o o

def toObjectBoundAt (o : ObjId) (address : Nat) (size : Nat) : Ptr :=
  ⟨some o, address, 0, some size⟩

def toObjectBound (o : ObjId) (size : Nat) : Ptr := toObjectBoundAt o o size

theorem renameAddress_toObjectAt (resolve : ObjId → Nat) (o : ObjId) (address : Nat) :
    renameAddress resolve (toObjectAt o address) = toObjectAt o (resolve o) := by
  rfl

theorem renameAddress_toObject (resolve : ObjId → Nat) (o : ObjId) :
    renameAddress resolve (toObject o) = toObjectAt o (resolve o) := by
  rfl

theorem renameAddress_toObjectBoundAt (resolve : ObjId → Nat) (o : ObjId)
    (address size : Nat) :
    renameAddress resolve (toObjectBoundAt o address size) =
      toObjectBoundAt o (resolve o) size := by
  rfl

theorem renameAddress_toObjectBound (resolve : ObjId → Nat) (o : ObjId) (size : Nat) :
    renameAddress resolve (toObjectBound o size) =
      toObjectBoundAt o (resolve o) size := by
  rfl


/-- PNVI-style exposure used by the default C address instance.  Zero is
reserved for the null pointer; object placements are therefore exposed as
positive integers.  A later memory instance may replace this bijection with
any aligned, non-overlapping placement map. -/
def exposedAddress (p : Ptr) : Int :=
  match p.obj with
  | none => 0
  | some _ => (p.address : Int) + 1

theorem exposedAddress_renameAddress (resolve : ObjId → Nat) (p : Ptr) :
    exposedAddress (Ptr.renameAddress resolve p) =
      match p.obj with
      | none => 0
      | some o => (resolve o : Int) + 1 := by
  cases h : p.obj <;> simp [exposedAddress, Ptr.renameAddress, h]

theorem exposedAddress_address (p : Ptr) (address : Nat) :
    exposedAddress {p with address := address} =
      match p.obj with
      | none => 0
      | some _ => (address : Int) + 1 := by
  cases h : p.obj <;> simp [exposedAddress, h]

@[simp] theorem exposedAddress_toObjectAt (o : ObjId) (address : Nat) :
    exposedAddress (toObjectAt o address) = (address : Int) + 1 := by
  simp [exposedAddress, toObjectAt]

theorem exposedAddress_provenance_irrel (o₁ o₂ : ObjId) (address : Nat) :
    exposedAddress (toObjectAt o₁ address) = exposedAddress (toObjectAt o₂ address) := by
  simp [exposedAddress_toObjectAt]

/- A raw integer does not carry an exposure witness.  PNVI-ae-udi therefore
   refuses every non-null recovery until an address-exposure map is supplied
   by the memory instance.  This keeps an arbitrary integer from fabricating
   provenance for object `n - 1`; zero remains the null pointer constant. -/
def fromExposedAddress (n : Int) : Option Ptr :=
  if n == 0 then some null else none

@[simp] theorem exposedAddress_null : exposedAddress Ptr.null = 0 := by
  simp [exposedAddress, Ptr.null]

theorem exposedAddress_nonnull (p : Ptr) (hp : p.obj.isSome) :
    0 < exposedAddress p := by
  cases h : p.obj with
  | none => rw [h] at hp; simp at hp
  | some o => simp [exposedAddress, h]

@[simp] theorem fromExposedAddress_zero : fromExposedAddress 0 = some Ptr.null := by
  simp [fromExposedAddress]

theorem fromExposedAddress_ne_zero (n : Int) (hn : n ≠ 0) :
    fromExposedAddress n = none := by
  simp [fromExposedAddress, hn]

@[simp] theorem fromExposedAddress_negative (n : Int) (hn : n < 0) :
    fromExposedAddress n = none := by
  have hn0 : ¬ n = 0 := by omega
  simp [fromExposedAddress, hn0]

@[simp] theorem fromExposedAddress_positive_none (n : Int) (hn : 0 < n) :
    fromExposedAddress n = none := by
  have hn0 : ¬ n = 0 := by omega
  simp [fromExposedAddress, hn0]

theorem fromExposedAddress_exposed_nonnull (p : Ptr) (hp : p.obj.isSome) :
    fromExposedAddress (exposedAddress p) = none := by
  exact fromExposedAddress_positive_none _ (exposedAddress_nonnull p hp)

theorem fromExposedAddress_exposed_null :
    fromExposedAddress (exposedAddress Ptr.null) = some Ptr.null := by
  simp [exposedAddress_null]

end Ptr

inductive CByte where
  | conc (b : UInt8)
  /-- A byte whose payload is known only under the supplied bit mask.
  Unknown bits remain representation-unknown while known bits retain their
  concrete payload.  This is used by bit-field read-modify-write, where a
  field can update a known subset of an otherwise indeterminate storage byte. -/
  | masked (value mask : UInt8)
  | ptrByte (p : Ptr) (k : Nat)
  | ptrIntByte (p : Ptr) (k : Nat)
  /-- A function pointer's identity, kept as a parser declaration id rather
  than an ABI address.  This token is only stored/loaded by the function
  pointer bridge in the expression layer. -/
  | funByte (id : DeclarationId)
  | indet
deriving Repr, Inhabited, BEq

def CByte.renameAddress (resolve : ObjId → Nat) : CByte → CByte
  | .conc b => .conc b
  | .masked value mask => .masked value mask
  | .ptrByte p k => .ptrByte (Ptr.renameAddress resolve p) k
  | .ptrIntByte p k => .ptrIntByte (Ptr.renameAddress resolve p) k
  | .funByte id => .funByte id
  | .indet => .indet

theorem CByte.renameAddress_beq_funByte
    (resolve : ObjId → Nat) (b : CByte) (id : DeclarationId) :
    (CByte.renameAddress resolve b == CByte.funByte id) =
      (b == CByte.funByte id) := by
  cases b <;> rfl

theorem CByte.renameAddress_beq_conc
    (resolve : ObjId → Nat) (b : CByte) (v : UInt8) :
    (CByte.renameAddress resolve b == CByte.conc v) =
      (b == CByte.conc v) := by
  cases b <;> rfl

theorem CByte.renameAddress_beq_indet
    (resolve : ObjId → Nat) (b : CByte) :
    (CByte.renameAddress resolve b == CByte.indet) =
      (b == CByte.indet) := by
  cases b <;> rfl

/-! A placement map intentionally overwrites the concrete address carried by a
pointer.  Since the derived pointer equality also observes that field, a
general byte-equality commutation theorem is false for malformed pointer
representations.  Valid-memory invariants must therefore constrain stored
pointer bytes before a pointer-load renaming theorem can be stated. -/
theorem CByte.renameAddress_beq_not_general :
    let rename : ObjId → Nat := fun _ => 7
    let q₁ : Ptr := ⟨some 0, 11, 0, none⟩
    let q₂ : Ptr := ⟨some 0, 22, 0, none⟩
    (CByte.ptrByte (Ptr.renameAddress rename q₁) 0 ==
      CByte.ptrByte (Ptr.renameAddress rename q₂) 0) ≠
    (CByte.ptrByte q₁ 0 == CByte.ptrByte q₂ 0) := by
  decide

/-- A C value. `undef` is an indeterminate value that reached a use,
which every consumer refuses. -/
inductive CVal where
  | int (ty : IntTy) (v : Int)
  /-- IEEE binary32 and binary64 values under the pinned profile.  The
  shared SoftFloat models carry the exact parser-rounded bit pattern and
  operations; `long double` has no constructor and stays loud. -/
  | float32 (v : Float32.Model)
  | float64 (v : Float.Model)
  | ptr (p : Ptr)
  | ptrInt (p : Ptr)
  /-- C23 function pointer identity, represented by Clang's declaration id;
  no machine address or calling convention is modeled. -/
  | funPtr (id : DeclarationId)
  | aggregate (ty : String) (bytes : List CByte)
  | undef
deriving Repr, Inhabited, BEq

def CVal.renameAddress (resolve : ObjId → Nat) : CVal → CVal
  | .int ty v => .int ty v
  | .float32 f => .float32 f
  | .float64 f => .float64 f
  | .ptr p => .ptr (Ptr.renameAddress resolve p)
  | .ptrInt p => .ptrInt (Ptr.renameAddress resolve p)
  | .funPtr id => .funPtr id
  | .aggregate ty bs => .aggregate ty (bs.map (CByte.renameAddress resolve))
  | .undef => .undef

@[simp] theorem CByte.renameAddress_conc (resolve : ObjId → Nat) (b : UInt8) :
    CByte.renameAddress resolve (.conc b) = .conc b := by
  rfl

@[simp] theorem CByte.renameAddress_funByte (resolve : ObjId → Nat) (id : DeclarationId) :
    CByte.renameAddress resolve (.funByte id) = .funByte id := by
  rfl

@[simp] theorem CByte.renameAddress_indet (resolve : ObjId → Nat) :
    CByte.renameAddress resolve .indet = .indet := by
  rfl

@[simp] theorem CVal.renameAddress_ptr (resolve : ObjId → Nat) (p : Ptr) :
    CVal.renameAddress resolve (.ptr p) = .ptr (Ptr.renameAddress resolve p) := by
  rfl

@[simp] theorem CVal.renameAddress_ptrInt (resolve : ObjId → Nat) (p : Ptr) :
    CVal.renameAddress resolve (.ptrInt p) = .ptrInt (Ptr.renameAddress resolve p) := by
  rfl

@[simp] theorem CVal.renameAddress_aggregate (resolve : ObjId → Nat)
    (ty : String) (bs : List CByte) :
    CVal.renameAddress resolve (.aggregate ty bs) =
      .aggregate ty (bs.map (CByte.renameAddress resolve)) := by
  rfl

@[simp] theorem CVal.renameAddress_int (resolve : ObjId → Nat) (ty : IntTy) (v : Int) :
    CVal.renameAddress resolve (.int ty v) = .int ty v := by
  rfl

@[simp] theorem CVal.renameAddress_float32 (resolve : ObjId → Nat) (v : Float32.Model) :
    CVal.renameAddress resolve (.float32 v) = .float32 v := by
  rfl

@[simp] theorem CVal.renameAddress_float64 (resolve : ObjId → Nat) (v : Float.Model) :
    CVal.renameAddress resolve (.float64 v) = .float64 v := by
  rfl

@[simp] theorem CVal.renameAddress_funPtr (resolve : ObjId → Nat) (id : DeclarationId) :
    CVal.renameAddress resolve (.funPtr id) = .funPtr id := by
  rfl

@[simp] theorem CVal.renameAddress_undef (resolve : ObjId → Nat) :
    CVal.renameAddress resolve .undef = .undef := by
  rfl

theorem Ptr.renameAddress_comp
    (first second : ObjId → Nat) (p : Ptr) :
    (p.renameAddress first).renameAddress second =
      p.renameAddress (fun o => second o) := by
  cases h : p.obj <;> simp [Ptr.renameAddress, h]

theorem CByte.renameAddress_comp
    (first second : ObjId → Nat) (b : CByte) :
    CByte.renameAddress second (CByte.renameAddress first b) =
      CByte.renameAddress (fun o => second o) b := by
  cases b <;> simp [CByte.renameAddress, Ptr.renameAddress_comp]

theorem CByte.renameAddress_ptrByte
    (resolve : ObjId → Nat) (p : Ptr) (k : Nat) :
    CByte.renameAddress resolve (CByte.ptrByte p k) =
      CByte.ptrByte (Ptr.renameAddress resolve p) k := by
  rfl

theorem CByte.renameAddress_ptrIntByte
    (resolve : ObjId → Nat) (p : Ptr) (k : Nat) :
    CByte.renameAddress resolve (CByte.ptrIntByte p k) =
      CByte.ptrIntByte (Ptr.renameAddress resolve p) k := by
  rfl

theorem CVal.renameAddress_comp
    (first second : ObjId → Nat) (v : CVal) :
    CVal.renameAddress second (CVal.renameAddress first v) =
      CVal.renameAddress (fun o => second o) v := by
  cases v <;> simp [CVal.renameAddress, CByte.renameAddress_comp,
    Ptr.renameAddress_comp]

theorem Ptr.renameAddress_idem (resolve : ObjId → Nat) (p : Ptr) :
    (p.renameAddress resolve).renameAddress resolve = p.renameAddress resolve := by
  cases h : p.obj <;> simp [Ptr.renameAddress, h]

theorem CByte.renameAddress_idem (resolve : ObjId → Nat) (b : CByte) :
    CByte.renameAddress resolve (CByte.renameAddress resolve b) =
      CByte.renameAddress resolve b := by
  cases b <;> simp [CByte.renameAddress, Ptr.renameAddress_idem]

theorem CVal.renameAddress_idem (resolve : ObjId → Nat) (v : CVal) :
    CVal.renameAddress resolve (CVal.renameAddress resolve v) =
      CVal.renameAddress resolve v := by
  cases v <;> simp [CVal.renameAddress, CByte.renameAddress_idem,
    Ptr.renameAddress_idem]

theorem CByte.renameAddress_conc_list
    (resolve : ObjId → Nat) (bs : List UInt8) :
    (bs.map CByte.conc).map (CByte.renameAddress resolve) = bs.map CByte.conc := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [CByte.renameAddress, ih]

def CRes.renameAddress (resolve : ObjId → Nat) : CRes CVal → CRes CVal
  | .ok v => .ok (CVal.renameAddress resolve v)
  | .ub cause => .ub cause

@[simp] theorem CRes.renameAddress_ok (resolve : ObjId → Nat) (v : CVal) :
    CRes.renameAddress resolve (.ok v) = .ok (CVal.renameAddress resolve v) := by
  rfl

@[simp] theorem CRes.renameAddress_ub (resolve : ObjId → Nat) (cause : UB) :
    CRes.renameAddress resolve (.ub cause) = .ub cause := by
  rfl

@[simp] theorem CRes.isOk_renameAddress (resolve : ObjId → Nat) (r : CRes CVal) :
    (CRes.renameAddress resolve r).isOk = r.isOk := by
  cases r <;> rfl

theorem CRes.renameAddress_comp (first second : ObjId → Nat) (r : CRes CVal) :
    CRes.renameAddress second (CRes.renameAddress first r) =
      CRes.renameAddress (fun o => second o) r := by
  cases r <;> simp [CRes.renameAddress, CVal.renameAddress_comp]

theorem CRes.renameAddress_bind (resolve : ObjId → Nat)
    (r : CRes CVal) (f : CVal → CRes CVal)
    (hf : ∀ v, CRes.renameAddress resolve (f v) =
      f (CVal.renameAddress resolve v)) :
    CRes.renameAddress resolve (r.bind f) =
      (CRes.renameAddress resolve r).bind f := by
  cases r
  · exact hf _
  · rfl

/-! ## §6.5.6-§6.5.8 Arithmetic — where the split lives

Each operation computes the MATHEMATICAL result first, then decides by
signedness: unsigned reduces modulo (§6.2.5p11), signed refuses out of
range (§6.5.1p5). Additive and multiplicative operators are §6.5.6 and
§6.5.7; shifts are §6.5.8. -/

/-- Close a mathematical result into `t`: wrap if unsigned, refuse if
signed and out of range. **This function IS the decision.**

C23 §6.5.1p5 — "if an exceptional condition occurs during the evaluation
of an expression (that is, if the result is not mathematically defined or
not in the range of representable values for its type), the behavior is
undefined" — is the hook the signed arm hangs on (**`J.2(35)`**). The
unsigned arm never reaches it: §6.2.5p11 makes unsigned arithmetic
modular by definition, so no exceptional condition arises and there is
nothing to refuse.

**The asymmetry is the standard's, not a modeling choice.** -/
def close (op : String) (t : IntTy) (v : Int) : CRes CVal :=
  if t.inRange v then .ok (.int t v)
  else if t.signed then .ub (.signedOverflow op t v)
  else .ok (.int t (t.wrap v))

@[simp] theorem CRes.renameAddress_close (resolve : ObjId → Nat)
    (op : String) (t : IntTy) (v : Int) :
    CRes.renameAddress resolve (close op t v) = close op t v := by
  by_cases hrange : t.inRange v = true
  · simp [close, hrange, CRes.renameAddress, CVal.renameAddress]
  · by_cases hsigned : t.signed = true
    · simp [close, hrange, hsigned, CRes.renameAddress, CVal.renameAddress]
    · simp [close, hrange, hsigned, CRes.renameAddress, CVal.renameAddress]

def addOp (t : IntTy) (a b : Int) : CRes CVal := close "+" t (a + b)
def subOp (t : IntTy) (a b : Int) : CRes CVal := close "-" t (a - b)
def mulOp (t : IntTy) (a b : Int) : CRes CVal := close "*" t (a * b)
def negOp (t : IntTy) (a : Int) : CRes CVal := close "-" t (-a)

@[simp] theorem CRes.renameAddress_addOp (resolve : ObjId → Nat)
    (t : IntTy) (a b : Int) :
    CRes.renameAddress resolve (addOp t a b) = addOp t a b := by
  simp [addOp]

@[simp] theorem CRes.renameAddress_subOp (resolve : ObjId → Nat)
    (t : IntTy) (a b : Int) :
    CRes.renameAddress resolve (subOp t a b) = subOp t a b := by
  simp [subOp]

@[simp] theorem CRes.renameAddress_mulOp (resolve : ObjId → Nat)
    (t : IntTy) (a b : Int) :
    CRes.renameAddress resolve (mulOp t a b) = mulOp t a b := by
  simp [mulOp]

@[simp] theorem CRes.renameAddress_negOp (resolve : ObjId → Nat)
    (t : IntTy) (a : Int) :
    CRes.renameAddress resolve (negOp t a) = negOp t a := by
  simp [negOp]

/-- C23 §6.5.6p7: the quotient is "the algebraic quotient with any
fractional part discarded" — footnote 104 calls this *truncation toward
zero*. That is `Int.tdiv`, NOT Lean's `/` on `Int`, which FLOORS.

§6.5.6p6: a zero second operand is undefined (**`J.2(41)`**), and the
same paragraph is why `INT_MIN / -1` refuses — its quotient is not
representable, so §6.5.1p5's exceptional condition applies
(**`J.2(35)`**).

Getting the truncation wrong is the `pyfloordiv` divergence class the
ctwin README names as #1, met here from the C side.

*(Citation note: C17 §6.5.5. C23's inserted §6.5.1 "General" shifted
it.)* -/
def divOp (t : IntTy) (a b : Int) : CRes CVal :=
  if b == 0 then .ub (.divideByZero "/")
  else if t.signed && a == t.minVal && b == -1 then .ub .divideOverflow
  else close "/" t (Int.tdiv a b)

@[simp] theorem CRes.renameAddress_divOp (resolve : ObjId → Nat)
    (t : IntTy) (a b : Int) :
    CRes.renameAddress resolve (divOp t a b) = divOp t a b := by
  by_cases hzero : b == 0
  · simp [divOp, hzero]
  · by_cases hover : t.signed && a == t.minVal && b == -1
    · simp [divOp, hzero, hover]
    · simp [divOp, hzero, hover]

/-- C23 §6.5.6p7: the remainder pairs with the truncating quotient, so
`(a/b)*b + a%b == a` and `a % b` takes the sign of `a`. Same two UB arms
as `divOp` — **`J.2(41)`** for the zero divisor, **`J.2(35)`** for
`INT_MIN % -1`. -/
def modOp (t : IntTy) (a b : Int) : CRes CVal :=
  if b == 0 then .ub (.divideByZero "%")
  else if t.signed && a == t.minVal && b == -1 then .ub .divideOverflow
  else close "%" t (Int.tmod a b)

@[simp] theorem CRes.renameAddress_modOp (resolve : ObjId → Nat)
    (t : IntTy) (a b : Int) :
    CRes.renameAddress resolve (modOp t a b) = modOp t a b := by
  by_cases hzero : b == 0
  · simp [modOp, hzero]
  · by_cases hover : t.signed && a == t.minVal && b == -1
    · simp [modOp, hzero, hover]
    · simp [modOp, hzero, hover]

/-- `<<`, C23 §6.5.8 (C17 §6.5.7).

§6.5.8p3 — the count must be non-negative and less than the width of the
promoted left operand, else undefined (**`J.2(48)`**).
§6.5.8p4 — if the promoted left operand has signed type, its value must
be non-negative AND the result must be representable, else undefined
(**`J.2(49)`**).

All four failures are distinct causes, because a refusal a human cannot
act on is a refusal that has not done its job. -/
def shlOp (t : IntTy) (a b : Int) : CRes CVal :=
  if b < 0 then .ub (.shiftCountNegative b)
  else if b ≥ (t.bits : Int) then .ub (.shiftCountTooLarge b t.bits)
  else if t.signed && a < 0 then .ub (.shiftNegativeOperand a)
  else
    let r := a * (2 : Int) ^ b.toNat
    if t.signed && !t.inRange r then .ub (.shiftOverflow a b t)
    else close "<<" t r

@[simp] theorem CRes.renameAddress_shlOp (resolve : ObjId → Nat)
    (t : IntTy) (a b : Int) :
    CRes.renameAddress resolve (shlOp t a b) = shlOp t a b := by
  by_cases hneg : b < 0
  · simp [shlOp, hneg]
  · by_cases hwidth : b ≥ (t.bits : Int)
    · simp [shlOp, hneg, hwidth]
    · by_cases hsign : t.signed && a < 0
      · simp [shlOp, hneg, hwidth, hsign]
      · by_cases hover : t.signed && !t.inRange (a * (2 : Int) ^ b.toNat)
        · simp [shlOp, hneg, hwidth, hsign, hover]
        · simp [shlOp, hneg, hwidth, hsign, hover]

/-- `>>`, C23 §6.5.8. The count is constrained exactly as for `<<`
(§6.5.8p3, **`J.2(48)`**).

§6.5.8p5: on a non-negative signed value, or an unsigned one, the result
is the quotient by `2^count`. **On a NEGATIVE signed value the result is
implementation-defined** — not undefined — so it is a profile question,
not a refusal. The profile answers it with `arithmetic_right_shift`,
whose Annex J home is **`J.3.6(4)`** ("the results of some bitwise
operations on signed integers"), a catch-all that does not name shifts;
§6.5.8p5 is the precise citation.

The profile gate checks `arithmetic_right_shift` before an envelope is
accepted. `Int.fdiv` floors, which is the arithmetic-shift answer pinned by
that fact. -/
def shrOp (t : IntTy) (a b : Int) : CRes CVal :=
  if b < 0 then .ub (.shiftCountNegative b)
  else if b ≥ (t.bits : Int) then .ub (.shiftCountTooLarge b t.bits)
  else close ">>" t (Int.fdiv a ((2 : Int) ^ b.toNat))

@[simp] theorem CRes.renameAddress_shrOp (resolve : ObjId → Nat)
    (t : IntTy) (a b : Int) :
    CRes.renameAddress resolve (shrOp t a b) = shrOp t a b := by
  by_cases hneg : b < 0
  · simp [shrOp, hneg]
  · by_cases hwidth : b ≥ (t.bits : Int)
    · simp [shrOp, hneg, hwidth]
    · simp [shrOp, hneg, hwidth]

/-! ### §6.5.11-§6.5.13 — the bitwise operators

`&`, `^` and `|` act on the OBJECT REPRESENTATION, so they are defined
through the unsigned residue and closed back into the type. Under C23
this is fully determined: §6.2.6.2p2 mandates two's complement, so a
signed operand has exactly one representation. *(`J.3.6(4)` — "the
results of some bitwise operations on signed integers" — is the
implementation-defined catch-all, and the two's-complement mandate is
what empties it for these three. It still covers `>>` of a negative
value, which is why `shrOp` cites the profile.)*

Measured: 35 sites — `&` 13, `|` 15, `^` 7. No arm can overflow, because
an N-bit pattern combined with an N-bit pattern is an N-bit pattern. -/

/-- The value's object representation, as a natural number. -/
def IntTy.residue (t : IntTy) (v : Int) : Nat :=
  let m := t.modulus
  (((v % m) + m) % m).toNat

def bitAnd (t : IntTy) (a b : Int) : Int := t.wrap ((t.residue a &&& t.residue b : Nat))
def bitOr (t : IntTy) (a b : Int) : Int := t.wrap ((t.residue a ||| t.residue b : Nat))
def bitXor (t : IntTy) (a b : Int) : Int := t.wrap ((t.residue a ^^^ t.residue b : Nat))
/-! §6.5.4.3p4: complement each bit of the promoted operand.  The mask is
the operand's complete N-bit representation, so signed and unsigned values
share the same representation rule and `wrap` closes it back into the type. -/
def bitNot (t : IntTy) (a : Int) : Int :=
  t.wrap ((t.residue a ^^^ ((2 : Nat) ^ t.bits) - 1 : Nat))

/-- Integer conversion, C23 §6.3.1.3.

**§6.3.1.3p2 — to an unsigned type**: defined as reduction modulo `2^N`,
and has been since C89. Not in Annex J; nothing to pin.

**§6.3.1.3p3 — to a signed type, when the value is not representable**:
"either the result is implementation-defined or an implementation-defined
signal is raised." This is **`J.3.6(3)`**.

> **CORRECTED at M2 inch 2.** This docstring previously said C23
> *mandates* the two's-complement result and that the `-std=c23` pin was
> therefore load-bearing here. **It does not.** N3220 §6.3.1.3p3 is
> word-for-word identical to C11 and C17, and `J.3.6(3)` still lists the
> behavior as implementation-defined. What C23 *did* change is signed
> REPRESENTATION (§6.2.6.2p6 NOTE 2, and see `minVal`) — representation
> mandated, conversion rule untouched.

So the wrap below is **not the standard's answer; it is the profile's.**
The fact is `uint_to_int_wraps` in `docs/c-profile.json`, expression
`(int)0x80000000u == INT_MIN`, measured true on both development hosts
and marked `depended_on` — because `VM_VAL` (sunfish.c L652) needs it for
the move ordering. A third host that raised a signal instead would fail
`harness/c_profile_probe.py --check`, loudly, which is exactly the
service the profile exists to provide and which a false appeal to the
standard would have silently withdrawn.

Modeling the signal arm is not owed: no host in the profile raises one,
and inventing an unraised signal would be inventing behavior. -/
def convert (to : IntTy) (v : Int) : CVal :=
  if to == IntTy.bool_ then .int to (if v == 0 then 0 else 1)
  else .int to (to.wrap v)

@[simp] theorem CVal.renameAddress_convert (resolve : ObjId → Nat)
    (to : IntTy) (v : Int) :
    CVal.renameAddress resolve (convert to v) = convert to v := by
  simp only [convert]
  split <;> simp [CVal.renameAddress]

/-! ## Gates

The boundary cases `docs/c-semantics-design.md` §7 names for this inch.
They are the decision, executed.

Each block names the clause it gates, so a reader holding N3220 can check
the gate against the paragraph rather than against this file's prose. -/

-- unsigned WRAPS: UINT_MAX + 1 = 0, defined
#guard mulOp IntTy.uint 1 1 == .ok (.int IntTy.uint 1)
#guard addOp IntTy.uint 4294967295 1 == .ok (.int IntTy.uint 0)
#guard subOp IntTy.uint 0 1 == .ok (.int IntTy.uint 4294967295)

-- ...and the 64-bit wrap `mix64` actually performs
#guard (mulOp IntTy.ulong 0x9e3779b97f4a7c15 0xff51afd7ed558ccd).isOk

-- signed REFUSES: INT_MAX + 1 is undefined, not wrapped
#guard addOp IntTy.int_ 2147483647 1 == .ub (.signedOverflow "+" IntTy.int_ 2147483648)
#guard subOp IntTy.int_ (-2147483648) 1 == .ub (.signedOverflow "-" IntTy.int_ (-2147483649))
#guard !(mulOp IntTy.int_ 2147483647 2).isOk
#guard !(negOp IntTy.int_ (-2147483648)).isOk
-- ...but stays quiet inside the range
#guard addOp IntTy.int_ 2147483646 1 == .ok (.int IntTy.int_ 2147483647)

-- division: both UB arms, and truncation toward zero
#guard divOp IntTy.int_ 1 0 == .ub (.divideByZero "/")
#guard modOp IntTy.int_ 1 0 == .ub (.divideByZero "%")
#guard divOp IntTy.int_ (-2147483648) (-1) == .ub .divideOverflow
#guard divOp IntTy.int_ (-7) 2 == .ok (.int IntTy.int_ (-3))   -- C truncates; Lean's / would floor to -4
#guard modOp IntTy.int_ (-7) 2 == .ok (.int IntTy.int_ (-1))   -- sign of the dividend

-- shifts: the four distinct causes
#guard shlOp IntTy.int_ 1 32 == .ub (.shiftCountTooLarge 32 32)
#guard shlOp IntTy.int_ 1 (-1) == .ub (.shiftCountNegative (-1))
#guard shlOp IntTy.int_ (-1) 1 == .ub (.shiftNegativeOperand (-1))
#guard !(shlOp IntTy.int_ 2147483647 1).isOk
#guard shlOp IntTy.int_ 1 12 == .ok (.int IntTy.int_ 4096)      -- `1 << 12`, sunfish.c L411
#guard shlOp IntTy.uint 1 31 == .ok (.int IntTy.uint 2147483648)

-- conversion TO UNSIGNED is defined by the standard (§6.3.1.3p2, since C89)
#guard convert IntTy.uint (-1) == .int IntTy.uint 4294967295
#guard convert IntTy.uchar (-56) == .int IntTy.uchar 200

-- conversion TO SIGNED out of range is IMPLEMENTATION-DEFINED (§6.3.1.3p3,
-- J.3.6(3)) and these two gates are the PROFILE's answer, not the standard's.
-- `uint_to_int_wraps` in docs/c-profile.json: `(int)0x80000000u == INT_MIN`,
-- measured true on both hosts and depended on by VM_VAL (sunfish.c L652).
#guard convert IntTy.int_ 0x80000000 == .int IntTy.int_ (-2147483648)
#guard convert IntTy.char_ 200 == .int IntTy.char_ (-56)               -- char_signed, J.3.5(5)

-- bitwise: on the representation, and closed back into the type
#guard bitAnd IntTy.int_ 12 10 == 8            -- 1100 & 1010 = 1000
#guard bitOr IntTy.int_ 12 10 == 14
#guard bitXor IntTy.int_ 12 10 == 6
#guard bitAnd IntTy.int_ (-1) 255 == 255       -- -1 is all-ones under two's complement
#guard bitXor IntTy.int_ (-1) (-1) == 0
#guard bitNot IntTy.int_ 0 == -1
#guard bitNot IntTy.uint 0 == 4294967295
#guard bitOr IntTy.uint 0 4294967295 == 4294967295
#guard bitAnd IntTy.char_ (-1) 255 == -1       -- 8-bit: all-ones closes back to -1

-- the range invariant the whole model rests on
#guard IntTy.int_.minVal == -2147483648 && IntTy.int_.maxVal == 2147483647
#guard IntTy.uint.maxVal == 4294967295 && IntTy.uint.minVal == 0
#guard IntTy.char_.minVal == -128 && IntTy.char_.maxVal == 127
#guard IntTy.ulong.maxVal == 18446744073709551615

end LeanModels.C.C23
