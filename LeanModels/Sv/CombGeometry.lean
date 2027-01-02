import LeanModels.Sv.SemGeometryTactic
import Lean
import LeanModels.Sv.SemGeometry
import LeanModels.Sv.CombViewMain
import LeanModels.Sv.Comb2Proc

namespace LeanModels.Sv

/-- A successful pass in a permitted process order rules out both forms
of the geometry refusal. Its only process would have been unsupported. -/
theorem PDesign.semGeometry_of_pass {d : PDesign} {lib : List PDesign} {args : List Int}
    {build : Unit → Design2} {order : List Nat} {fuel : Nat} {st out : SvState}
    (h : combPass2 (d.guardSem lib args build) fuel st order = .ok out)
    (hp : order.Perm (d.guardSem lib args build).combIndices) :
    d.semGeometry lib args = .ok () := by
  unfold PDesign.guardSem at h hp
  cases hg : d.semGeometry lib args with
  | ok u => cases u; rfl
  | timeout | unsupported =>
    rw [hg] at hp h
    change order.Perm [0] at hp
    obtain rfl := List.perm_singleton.mp hp
    cases h

/-- Recover geometry from a completed snapshot. The first settling pass
must have succeeded in the order chosen by the schedule. -/
macro "sv_snapshot_geometry " sched:ident run:ident snapshot:ident : tactic =>
  `(tactic| (
    obtain ⟨fuel, _, _, k, _, _, _, step⟩ := ($run).snapshot_step $snapshot
    obtain ⟨_, settle, _⟩ := Res.bind_eq_ok.mp step
    cases fuel with
    | zero => cases settle
    | succ f =>
      obtain ⟨_, pass, _⟩ := Res.bind_eq_ok.mp settle
      exact PDesign.semGeometry_of_pass pass (($sched).choose_perm k _)))

/-- A refused geometry has just one unsupported process. It cannot
participate in an assignment cycle. -/
theorem PDesign.acyclic_of_geometry_failure {d : PDesign} {lib : List PDesign}
    {args : List Int} {build : Unit → Design2} (h : d.semGeometry lib args ≠ .ok ()) :
    Acyclic (d.guardSem lib args build) := by
  have he (msg : String) : Acyclic (.errorDesign d.name msg) := by
    refine ⟨fun _ => 0, ?_⟩
    intro i j ti ei tj ej w hi
    cases i <;> simp [Design2.errorDesign] at hi
  unfold PDesign.guardSem
  cases hg : d.semGeometry lib args with
  | ok u => cases u; exact (h hg).elim
  | timeout | unsupported => exact he _

/-- A combinational profile excludes the loud design at this point. -/
theorem PDesign.guardSem_of_comb {d : PDesign} {lib : List PDesign} {args : List Int}
    {build : Unit → Design2} (h : CombDesign (d.guardSem lib args build)) :
    d.guardSem lib args build = build () := by
  unfold PDesign.guardSem at h ⊢
  cases hg : d.semGeometry lib args with
  | ok u => cases u; rfl
  | timeout | unsupported =>
    rw [hg] at h
    exact False.elim (CombView.errorDesign_not_comb _ _ h)

/-- A successful procedural lowering excludes the loud design as well. -/
theorem PDesign.guardSem_of_lowerComb {d : PDesign} {lib : List PDesign} {args : List Int}
    {build : Unit → Design2} {out : Design2}
    (h : (d.guardSem lib args build).lowerComb = some out) :
    d.guardSem lib args build = build () := by
  unfold PDesign.guardSem at h ⊢
  cases hg : d.semGeometry lib args with
  | ok u => cases u; rfl
  | timeout | unsupported =>
    rw [hg] at h
    cases h

end LeanModels.Sv

open Lean Meta
namespace LeanModels.Sv.CombView

/-- Recognize a checked scalar family without reducing the decision on an
open parameter. Only the body is used to read the design summary. Every
subsequent change of design needs the equation from geometryEq?. -/
def scalarGuard? : Lean.Expr → Nat → MetaM (Option Lean.Expr)
  | _, 0 => pure none
  | e, fuel + 1 => do
    let e := e.consumeMData
    if e.isAppOfArity ``LeanModels.Sv.PDesign.guardSem 4 then return some e
    if e.isAppOf ``LeanModels.Sv.PDesign.instantiateGDAlias2 ||
       e.isAppOf ``LeanModels.Sv.PDesign.instantiateHDAlias2 ||
       e.isAppOf ``LeanModels.Sv.PDesign.instantiateGD2 then return none
    match ← unfoldDefinition? e with
    | some e' => scalarGuard? e' fuel
    | none => return none

def scalarBody (guard : Lean.Expr) : Lean.Expr :=
  (mkApp guard.appArg! (mkConst ``Unit.unit)).headBeta

/-- The loud scalar design cannot be combinational and cannot lower.
Use the profile or lowering for this very application, or an explicit
proof of agreement. A concrete point can also reduce in the kernel. -/
def geometryEq? (D : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let some guard ← scalarGuard? D 8 | return none
  let #[pd, lib, args, build] := guard.getAppArgs | throwError "malformed scalar guard"
  let goal ← mkEq D (scalarBody guard)
  let check := mkApp3 (mkConst ``LeanModels.Sv.PDesign.semGeometry) pd lib args
  let cs := #[pd, lib, args, build]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t := (← instantiateMVars d.type).consumeMData
    if t.isAppOfArity ``LeanModels.Sv.CombDesign 1 && t.appArg! == D then
      let pf := mkAppN (mkConst ``LeanModels.Sv.PDesign.guardSem_of_comb) (cs.push d.toExpr)
      return some (← mkExpectedTypeHint pf goal)
    let some (_, lhs, rhs) := t.eq? | continue
    if lhs.isAppOfArity ``LeanModels.Sv.Design2.lowerComb 1 && lhs.appArg! == D &&
        rhs.isAppOfArity ``Option.some 2 then
      let pf := mkAppN (mkConst ``LeanModels.Sv.PDesign.guardSem_of_lowerComb)
        (cs ++ #[rhs.appArg!, d.toExpr])
      return some (← mkExpectedTypeHint pf goal)
    if lhs.isAppOfArity ``LeanModels.Sv.Design2.firstLoud 1 && lhs.appArg! == D &&
        rhs.isAppOfArity ``Option.none 1 then
      let h := mkAppN (mkConst ``LeanModels.Sv.PDesign.semGeometry_of_guardSem) (cs.push d.toExpr)
      let pf := mkAppN (mkConst ``LeanModels.Sv.PDesign.guardSem_of_ok) #[pd, lib, args, h, build]
      return some (← mkExpectedTypeHint pf goal)
    if lhs.isAppOfArity ``LeanModels.Sv.PDesign.semGeometry 3 &&
        rhs.isAppOfArity ``LeanModels.Sv.Res.ok 2 && lhs.getAppArgs[0]! == pd &&
        lhs.getAppArgs[1]! == lib then
      -- A monadic test inside the conjunction would run even on an
      -- unrelated equality with a bare constant on the left.
      if ← isDefEq lhs.appArg! args then
        let pf := mkAppN (mkConst ``LeanModels.Sv.PDesign.guardSem_of_ok)
          #[pd, lib, args, d.toExpr, build]
        return some (← mkExpectedTypeHint pf goal)
  if let some h ← LeanModels.Sv.SemGeometry.provePoint? pd lib args check then
    let pf := mkAppN (mkConst ``LeanModels.Sv.PDesign.guardSem_of_ok) #[pd, lib, args, h, build]
    return some (← mkExpectedTypeHint pf goal)
  unless check.hasFVar do
    -- Do not normalize the two designs to check their equality. A closed
    -- geometry check has its own decidable proposition and kernel proof.
    if let some h ← LeanModels.Sv.SemGeometry.tryGeometryProof? check (← `(tactic| decide +kernel)) then
      let pf := mkAppN (mkConst ``LeanModels.Sv.PDesign.guardSem_of_ok) #[pd, lib, args, h, build]
      return some (← mkExpectedTypeHint pf goal)
  throwError "sv_comb: establish scalar declaration geometry at this parameter point: {check} = .ok ()"

end LeanModels.Sv.CombView

namespace LeanModels.Sv.CombView

/-- Compose two checked rewrites. The first can be absent on designs
presented directly through the lower-level instantiation functions. -/
def geometryTrans (D h : Lean.Expr) : MetaM Lean.Expr := do
  match ← geometryEq? D with
  | none => return h
  | some e => mkEqTrans e h

end LeanModels.Sv.CombView
