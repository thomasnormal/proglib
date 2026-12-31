import LeanModels.Sv.Param2
import LeanModels.Sv.Kernel.CoreMem

/-!
# Retained declaration to E-memory bridge

**Status: derived elaboration bridge.**  `UnpackedDecl` keeps the source
  declaration and symbolic bounds in the envelope.  This module evaluates fixed
  unpacked dimensions at a concrete parameter point and creates the corresponding
  native E memory shape/state.  One-rank shapes retain the historical
  label-indexed representation.  Nested fixed dimensions use the same native
  memory block with row-major flattened storage.  Dynamic, associative, queue
  and aggregate forms remain named loud boundaries.
-/

namespace LeanModels.Sv

open Kernel

def evalMemDim (env : IEnv) (d : PDim) : Except String (Int × Int) := do
  return (← evalConstInt env d.msb, ← evalConstInt env d.lsb)

def evalMemDims (env : IEnv) : List PDim → Except String (List (Int × Int))
  | [] => .ok []
  | d :: rest => do
      let head ← evalMemDim env d
      let tail ← evalMemDims env rest
      .ok (head :: tail)

def memDimProduct : List (Int × Int) → Nat
  | [] => 1
  | d :: rest => MemShape.dimCount d * memDimProduct rest

def PDecl.memShapeWithId? (env : IEnv) (pd : PDecl) (id : MemId) :
    Except String (Option MemShape) :=
  match pd.unpackedDims with
  | [] => .ok none
  | dims => do
      -- Declaration types may contain constant-function calls in their
      -- packed bounds (§13.4.3).  Close those calls through the existing
      -- evaluator before reading the memory element width, just as the
      -- scalar declaration route does.  `widthExact` is the corresponding
      -- exact-int path used by the executable loop tier.
      let ty ← closeTypeCalls env pd.type
      let w ← if env.exactLoops then ty.widthExact env else ty.width env
      let evaluated ← evalMemDims env dims
      if w == 0 then
        .error s!"decl '{pd.name}': zero-width unpacked element"
      else
        match evaluated with
        | [(msb, lsb)] =>
            .ok (some ({ name := pd.name, elemWidth := w, msb := msb, lsb := lsb, id := id, signed := pd.isSigned, twoState := pd.twoState, isNet := pd.isNet } : MemShape))
        | _ =>
            let total := memDimProduct evaluated
            if total == 0 then
              .error s!"decl '{pd.name}': zero-width unpacked dimension"
            else
              .ok (some ({ name := pd.name, elemWidth := w, msb := 0, lsb := Int.ofNat total - 1, dims := evaluated, id := id, signed := pd.isSigned, twoState := pd.twoState, isNet := pd.isNet } : MemShape))

/-- Compatibility view for source-shaped adapters that do not carry a scope
path.  Canonical elaboration uses `memShapeWithId?` with the declaration's
source ordinal. -/
def PDecl.memShape? (env : IEnv) (pd : PDecl) : Except String (Option MemShape) :=
  pd.memShapeWithId? env ({} : Kernel.MemId)

def PDesign.memShapesAt (env : IEnv) : PDesign → Except String (List MemShape)
  | d => go d.decls 0
where
  go : List PDecl → Nat → Except String (List MemShape)
    | [], _ => .ok []
    | pd :: rest, i => do
        let tail ← go rest (i + 1)
        match ← pd.memShapeWithId? env ({ decl := i } : Kernel.MemId) with
        | none => .ok tail
        | some shape => .ok (shape :: tail)

def PDesign.memStateAt (env : IEnv) (d : PDesign) : Except String MemState := do
  return MemState.ofShapes (← d.memShapesAt env)

/-! ## Source-shaped array targets

The flat `Lhs2` path cannot represent an unpacked cell: its slices address one
packed vector.  Keep that distinction explicit here.  A one-rank
`PLhs.arrayElem` is resolved against the declaration's source label range and
then uses the native `MemState` cell operation.  Out-of-range labels are the
LRM no-op/read-x behavior supplied by `MemBlock`; dynamic labels and partial
array selects remain loud. -/

def PDecl.memTarget? (env : IEnv) (pd : PDecl) (target : PLhs) :
    Except String (Option (MemShape × Int)) := do
  let some shape ← pd.memShape? env
    | .error s!"decl '{pd.name}': target is not an unpacked memory"
  match target with
  | .arrayElem n indices =>
      if n != pd.name then
        .error s!"array target '{n}' does not name declaration '{pd.name}'"
      else
        let expected := if shape.dims.isEmpty then 1 else shape.dims.length
        if indices.length != expected then
          .error s!"array target '{n}' has {indices.length} indices for {expected} unpacked dimensions"
        else
          let labels ← indices.mapM fun index =>
            match evalInt env index with
            | .ok i => .ok i
            | .error e => .error s!"array target '{n}' index: {e}"
          if shape.dims.isEmpty then
            .ok (some (shape, labels.head?.getD shape.oobIndex))
          else
            let flat := MemShape.flatLabels? shape.dims labels |>.map Int.ofNat
            .ok (some (shape, flat.getD shape.oobIndex))
  | .arrayPart n _ _ _ _ =>
      .error s!"array part target '{n}' is outside the one-cell E memory fragment"
  | _ => .error s!"target '{pd.name}' is not an unpacked array element"

def MemState.readTarget (env : IEnv) (pd : PDecl) (target : PLhs) (s : MemState) :
    Except String (Option LVec) := do
  match ← pd.memTarget? env target with
  | none => .ok none
  | some (shape, index) =>
      match s.lookup shape.name with
      | none => .error s!"memory '{shape.name}' is not present in E state"
      | some _ => .ok (s.read shape.name index)

def MemState.writeTarget (env : IEnv) (pd : PDecl) (target : PLhs)
    (value : LVec) (s : MemState) : Except String (Option MemState) := do
  match ← pd.memTarget? env target with
  | none => .ok none
  | some (shape, index) =>
      match s.write shape.name index value with
      | none => .error s!"memory '{shape.name}' is not present in E state"
      | some s' => .ok (some s')

private def memEnv : IEnv := { vals := [("S", 4)] }

private def memDecl : PDecl :=
  { name := "mem", type := .packed [⟨.int 7, .int 0⟩] (some 8),
    unpackedDims := [⟨.int 0, .binary (.m0 .sub) (.paramRef "S" none) (.int 1)⟩] }

#guard (memDecl.memShape? memEnv).toOption ==
  some ({ name := "mem", elemWidth := 8, msb := 0, lsb := 3 } : MemShape)
#guard (MemState.read (MemState.ofShapes
  [{ name := "mem", elemWidth := 8, msb := 0, lsb := 3 }]) "mem" 4).getD (LVec.ofNat 1 1) == LVec.xVec 8

private def memTarget : PLhs := .arrayElem "mem" [.int 2]

#guard match MemState.writeTarget memEnv memDecl memTarget (LVec.ofNat 8 165)
    (MemState.ofShapes [{ name := "mem", elemWidth := 8, msb := 0, lsb := 3 }]) with
  | .ok (some s) => (MemState.readTarget memEnv memDecl memTarget s).toOption ==
      some (some (LVec.ofNat 8 165))
  | _ => false
#guard match MemState.readTarget memEnv memDecl (.arrayElem "mem" [.int 9])
    (MemState.ofShapes [{ name := "mem", elemWidth := 8, msb := 0, lsb := 3 }]) with
  | .ok (some v) => v == LVec.xVec 8
  | _ => false
#guard match MemState.writeTarget memEnv memDecl (.arrayPart "mem" [.int 1]
    .range (.int 3) (.int 2)) (LVec.ofNat 2 3)
    (MemState.ofShapes [{ name := "mem", elemWidth := 8, msb := 0, lsb := 3 }]) with
  | .error _ => true
  | _ => false

end LeanModels.Sv

#print axioms LeanModels.Sv.PDecl.memShape?
#print axioms LeanModels.Sv.PDesign.memStateAt
