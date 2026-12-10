/- Canonical-E refusal for an input edge coinciding with always_comb startup.
IEEE 1800-2023 §§4.7 and 9.2.2.2.2 leave the time-zero active ordering open. -/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.time_zero_input_comb_e.agree
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 timeZeroInputComb
  from "Examples/system-verilog/sem2/time_zero_input_comb_e/time_zero_input_comb_e.sv.json"
/-! Issue 13 (2026-11-30, detectors 2026-12-01): a run starts at
`CoreMemDesign.startState` (every input x at time zero, `clk` driven to 0 at a
later time), so the input-edge time-zero race itself does not arise in a run;
the retired refusal's condition stays a coarse detector (`Schedule:input-edge`),
beside the §4.7 preemption detector.  Status "not established".  Simulator rows:
harness/sv/cases2.json `issue13_time_zero_input_comb_e`.  Restated pin:
before the change `timeZeroInputComb.e` refused with `Event:time-zero`; the
retained pre-change route still does. -/
#guard match timeZeroInputComb.e with
  | .ok E => (E.scheduleObligations.map fun o => (o.kind, o.signal)) ==
      [("Schedule:cross-step", "nxt")]
  -- Round 5: no obligation.  The always_comb's write window is read only by the flop,
  -- which runs on the clock's own step, never in a round with the comb (E3).
  | _ => false
#guard match PDesign.instantiateCoreMemFromRefusing { int32 := true, exactLoops := true }
    timeZeroInputComb.pdesign [] (PDesign.surfaceFuel []) with
  | .unsupported msg => msg.startsWith "Event:time-zero"
  | _ => false
end Examples.«system-verilog».sem2.time_zero_input_comb_e.agree
