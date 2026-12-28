import LeanModels.Sv.Param2
import LeanModels.Sv.Kernel.HierarchyCoreMem

namespace LeanModels.Sv

/-!
The checked loop header is the executable boundary used by the contained
legacy route.  A decided legacy trace is preserved when the gate accepts it.
When the gate rejects a disagreement, the checked route returns a loud
`unsupported` result instead of a different trace.
-/

def LoopFuelConservative {α : Type} (old new : Res α) : Prop :=
  old = .timeout ∨ new = old ∨ ∃ message, new = .unsupported message

theorem forValues2Checked_conservative (env : IEnv) (iterator : String)
    (init condition step : PExpr) :
    LoopFuelConservative
      (forValues2 env iterator init condition step)
      (forValues2Checked env iterator init condition step) := by
  cases hOld : forValues2 env iterator init condition step with
  | timeout =>
      simp [LoopFuelConservative, hOld]
  | unsupported message =>
      have hNoOk : ∀ values, forValues2 env iterator init condition step ≠ .ok values := by
        intro values h
        rw [hOld] at h
        cases h
      have hSame := forValues2Checked_of_not_ok hNoOk
      simp [LoopFuelConservative, hOld, hSame]
  | ok values =>
      cases hNew : forValues2Checked env iterator init condition step with
      | timeout =>
          exfalso
          unfold forValues2Checked at hNew
          rw [hOld] at hNew
          cases he : forValues2Exact env iterator init condition step with
          | timeout =>
              by_cases hc : forLoopCert env iterator init condition step = true <;>
                simp [he, hc] at hNew
          | unsupported message =>
              by_cases hc : forLoopCert env iterator init condition step = true <;>
                simp [he, hc] at hNew
          | ok exactValues =>
              by_cases hEq : exactValues = values <;>
                simp [he, hEq] at hNew
      | unsupported message =>
          simp [LoopFuelConservative, hOld, hNew]
      | ok checkedValues =>
          have hChecked := forValues2Checked_ok hNew
          have hOldChecked :
              forValues2 env iterator init condition step = .ok checkedValues :=
            hChecked.1
          have hValues : checkedValues = values := by
            injection hOldChecked.symm.trans hOld
          subst checkedValues
          simp [LoopFuelConservative, hOld, hNew]

/-!
The range certificate is the explicit fallback for headers such as `!=`
whose exact evaluator refuses the comparison.  In that arm the gate keeps
the legacy list verbatim.
-/
theorem forValues2Checked_of_certified_refusal
    {env : IEnv} {iterator : String} {init condition step : PExpr} {values : List Int}
    (hOld : forValues2 env iterator init condition step = .ok values)
    (hExact : ∀ exactValues,
      forValues2Exact env iterator init condition step ≠ .ok exactValues)
    (hCert : forLoopCert env iterator init condition step = true) :
    forValues2Checked env iterator init condition step = .ok values := by
  unfold forValues2Checked
  rw [hOld]
  cases hEval : forValues2Exact env iterator init condition step with
  | timeout =>
      simp [hEval, hCert]
  | unsupported message =>
      simp [hEval, hCert]
  | ok exactValues =>
      exact False.elim (hExact exactValues hEval)

/-!
The hierarchy entry applies the same containment check after child-instance
merging.  These two facts expose its changed set without unfolding the
hierarchy elaborator at callers.
-/
theorem Kernel.PDesign.instantiateE2H_eq_of_loopsCert
    {d : PDesign} {lib : List PDesign} {args : List Int} {E : Kernel.CoreMemDesign}
    (h : Kernel.CoreMemDesign.ofHierarchy d lib args = .ok E)
    (hc : E.loopsCert = true) :
    Kernel.PDesign.instantiateE2H d lib args = .ok E := by
  simp [Kernel.PDesign.instantiateE2H, h, hc]

theorem Kernel.PDesign.instantiateE2H_ok
    {d : PDesign} {lib : List PDesign} {args : List Int} {E : Kernel.CoreMemDesign}
    (h : Kernel.PDesign.instantiateE2H d lib args = .ok E) :
    Kernel.CoreMemDesign.ofHierarchy d lib args = .ok E ∧ E.loopsCert = true := by
  unfold Kernel.PDesign.instantiateE2H at h
  cases hu : Kernel.CoreMemDesign.ofHierarchy d lib args with
  | timeout => simp [hu] at h
  | unsupported message =>
      cases hf : d.decls.find? (fun pd => !pd.unpackedDims.isEmpty) with
      | none => simp [hu, hf] at h
      | some pd =>
          by_cases hm : message.startsWith "ConversionExpression:parameter-dependent-width"
          · simp [hu, hf, hm] at h
          · simp [hu, hf, hm] at h
  | ok E' =>
      rw [hu] at h
      simp only [Res.ok_bind] at h
      split at h
      · rename_i hc
        cases h
        exact ⟨rfl, hc⟩
      · cases h

/-!
The run2 and memory runners apply the width/generate check before
instantiation.  This result-valued wrapper records that exact boundary in
the semantic vocabulary, including the messages returned for a mismatch.
-/
def PDesign.int32ConstGate (d : PDesign) (args : List Int) : Res Unit :=
  match d.int32ConstChecks args with
  | [] => .ok ()
  | messages => .unsupported (String.intercalate " | " messages)

theorem PDesign.int32ConstGate_ok_iff {d : PDesign} {args : List Int} :
    d.int32ConstGate args = .ok () ↔ d.int32ConstChecks args = [] := by
  cases hc : d.int32ConstChecks args with
  | nil => simp [PDesign.int32ConstGate, hc]
  | cons first rest => simp [PDesign.int32ConstGate, hc]

theorem PDesign.int32ConstGate_unsupported_of_nonempty
    {d : PDesign} {args : List Int} (h : d.int32ConstChecks args ≠ []) :
    ∃ message, d.int32ConstGate args = .unsupported message := by
  cases hc : d.int32ConstChecks args with
  | nil => exact False.elim (h hc)
  | cons first rest =>
      exact ⟨String.intercalate " | " (first :: rest), by
        simp [PDesign.int32ConstGate, hc]⟩

end LeanModels.Sv

