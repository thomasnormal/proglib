import LeanModels.Sv.SemGeometryTactic
import LeanModels.Sv.Ingest2
import LeanModels.Sv.CombExhaustiveTactic

/-!
# The no-qualified-`case` premise of `sv_exhaustive`, at a parameter point of a parametric design

`sv_exhaustive` (`LeanModels/Sv/CombExhaustiveTactic.lean`) hands its lowering theorem the premise
`hnq : (X.sem N).processes.toList.any Process2.hasQualifiedCase = false`. It builds it from the static check
`NoQ.pdQ X.pdesign` (`ProcNoQualified.lean`). At admitted points `X.sem N` is the alias-guarded instantiation
`X.pdesign.instantiateGDAlias2 [↑N]` (`CombAlias2.lean`), and the premise is `NoQ.semAlias_noQ` with the design
passed EXPLICITLY. Left to unification, the design is a metavariable: `X.sem N` does not unfold to
`?d.instantiateGDAlias2 ?args` below the `processes` projection, so the elaboration of `(by sv_decide)` against
`NoQ.pdQ ?d = true` stopped with "Expected type must not contain metavariables". The theorems below are the
premise as the tactic now builds it, at the default point `W = 2` and at every `W`.

A declaration failure has only an unsupported process and hence no qualified case.
The design (`sv_exhaustive_param.sv`) is continuous only, so the alias guard is inert at every point
(`PDesign.instantiateGDAlias2_of_aliasInert`, `CombAliasInert.lean`), and the comb tactics read it at a symbolic
width; `sv_structure` closes the parameter agreement `hag` there from the range premise `hR` (the exact 32-bit
`int` reading of `W`).

Build: `lake build Examples.«system-verilog».sv_exhaustive_param.premise`.
-/

open LeanModels.Sv LeanModels.Sv.CombView

namespace Examples.«system-verilog».sv_exhaustive_param.premise

load_design_sv2 sv_exhaustive_param from "Examples/system-verilog/sv_exhaustive_param/sv_exhaustive_param.sv.json"

/-- The premise as `sv_exhaustive` builds it, at the default point. -/
theorem noQ_default : (sv_exhaustive_param.sem 2).processes.toList.any Process2.hasQualifiedCase = false :=
  NoQ.semAlias_noQ (d := sv_exhaustive_param.pdesign) (by sv_decide) _

/-- … at every point: the static check does not depend on the width. -/
theorem noQ_all (W : Nat) :
    (sv_exhaustive_param.sem W).processes.toList.any Process2.hasQualifiedCase = false := by
  unfold sv_exhaustive_param.sem PDesign.guardSem
  cases sv_exhaustive_param.pdesign.semGeometry [] [Int.ofNat W] with
  | ok u =>
    cases u
    exact NoQ.semAlias_noQ (d := sv_exhaustive_param.pdesign) (by sv_decide) _
  | unsupported | timeout => rfl

/-- IEEE 1800-2023 §§7.4 and 11.6–11.8. The upper label W-1 and
the parameter itself fit throughout the signed int range. -/
theorem sv_exhaustive_param_geometry (W : Nat) (hR : (W : Int) < 2147483648) :
    sv_exhaustive_param.pdesign.semGeometry [] [(W : Int)] = .ok () := by
  sv_sem_geometry sv_exhaustive_param.pdesign "W" W hR

#print axioms sv_exhaustive_param_geometry

-- IEEE 1800-2023 §§6.11 and 11.6–11.8. W-1 wraps at the signed minimum.
#guard match (sv_exhaustive_param.sem 2147483648).firstLoud with
  | some ("Instantiate", msg) => msg.startsWith "int32 range:"
  | _ => false

/-- The alias guard is inert at every point with agreeing declaration geometry. -/
theorem sem_eq (W : Nat)
    (hGeom : sv_exhaustive_param.pdesign.semGeometry [] [Int.ofNat W] = .ok ()) :
    sv_exhaustive_param.sem W = sv_exhaustive_param.pdesign.instantiateGD2 [(W : Int)] := by
  unfold sv_exhaustive_param.sem
  rw [PDesign.guardSem_of_ok hGeom]
  exact PDesign.instantiateGDAlias2_of_aliasInert (by decide) _

/-- The comb profile at every width in the `int` range, by `sv_structure` on the alias-guarded family. -/
theorem comb (W : Nat) (hW : 1 ≤ W) (hR : (W : Int) < 2147483648) :
    CombDesign (sv_exhaustive_param.sem W) := by
  sv_structure
  all_goals (intros; omega)

/-- info: 'Examples.«system-verilog».sv_exhaustive_param.premise.noQ_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms noQ_all

/-- info: 'Examples.«system-verilog».sv_exhaustive_param.premise.comb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms comb

end Examples.«system-verilog».sv_exhaustive_param.premise
