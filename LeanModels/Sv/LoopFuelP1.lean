import LeanModels.Sv.Param2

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

end LeanModels.Sv

