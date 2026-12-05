import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

open LeanModels.Sv LeanModels.Sv.Kernel

set_option maxRecDepth 100000 in
load_design_sv2 time_zero_comb_no_input_wall
  from "Examples/system-verilog/cores/picorv32/walls/time_zero_comb_no_input.sv.json"

/-! Issue 13 (2026-12-02): canonical E no longer refuses this module.  A run starts
at `CoreMemDesign.startState` (time zero, then `clk` driven low in a later action), and
the refusal's condition is kept as the coarse schedule detector `Schedule:input-edge`;
the status is "not established".  Restated pin: before the change `.e` refused with the
message below; the retained pre-change loader still does. -/
#guard match time_zero_comb_no_input_wall.e with
  | .ok E => (E.scheduleObligations.map fun o => (o.kind, o.signal)) == []
  -- Round 5: no obligation (the coarse input-edge entry of earlier rounds was an
  -- over-report: a run starts with no input changing at time zero).
  | _ => false
#guard match PDesign.instantiateCoreMemFromRefusing { int32 := true, exactLoops := true }
    time_zero_comb_no_input_wall.pdesign [] (PDesign.surfaceFuel []) with
  | .unsupported msg =>
      msg = "Event:time-zero: 4.7/9.2.2.2.2: input edge 'clk' can race the mandatory always_comb time-zero activation; canonical E refuses the unresolved startup ordering"
  | _ => false
/-! The receipt's row (time_zero_input_comb_check.py): `d` = 1, then the first rising
edge of `clk`; both simulators report q = x. -/
#guard (do
    let E ← time_zero_comb_no_input_wall.e
    let s0 ← E.startState
    let s1 ← E.step s0 [("d", LVec.ofNat 1 1)]
    let s2 ← E.step s1 [("clk", LVec.ofNat 1 1)]
    pure (SvState.showSignal (E.scalar.view s2.scalar) "q")) == Res.ok "x"
