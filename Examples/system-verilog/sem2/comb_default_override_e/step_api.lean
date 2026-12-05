import LeanModels.Sv.Ingest2
import LeanModels.Sv.SeqCycleStep

open LeanModels.Sv LeanModels.Sv.Kernel

namespace Examples.«system-verilog».sem2.comb_default_override_e

load_design_sv2 wall from
  "Examples/system-verilog/sem2/comb_default_override_e/comb_default_override.sv.json"

#guard match wall.e with
  | .ok E => E.hasComb = true && E.hasImplicit = false
  | _ => false

#guard (do
  let E ← wall.e
  let s0 ← E.startState
  let s1 ← E.step s0 [("clk", LVec.ofNat 1 0), ("en", LVec.ofNat 1 0),
    ("a", LVec.ofNat 1 0), ("b", LVec.ofNat 1 1)]
  let s2 ← E.step s1 [("clk", LVec.ofNat 1 1)]
  pure (SvState.showSignal (E.scalar.view s2.scalar) "q")) == Res.ok "0"

example {E : CoreMemDesign} {n : Nat} {before current : CoreMemState}
    {procs : List CoreMemProc}
    (hcomb : E.runComb before current procs = .ok current)
    (hsettled : E.settleCanonical E.env E.elems current procs = .ok current) :
    E.runCombSettleQuiesce (n + 1) before current procs = .ok current := by
  exact E.runCombSettleQuiesce_of_fixedpoint hcomb hsettled

end Examples.«system-verilog».sem2.comb_default_override_e
