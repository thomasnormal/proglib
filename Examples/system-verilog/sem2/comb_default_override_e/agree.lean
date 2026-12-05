import LeanModels.Sv.Ingest2
open LeanModels.Sv LeanModels.Sv.Kernel
namespace Examples.«system-verilog».sem2.comb_default_override_e
load_design_sv2 wall from "Examples/system-verilog/sem2/comb_default_override_e/comb_default_override.sv.json"
/-! Issue 13 (2026-11-30, detectors 2026-12-01): canonical E loads this design.
The input-edge time-zero race itself does not arise in a run (a run starts at
`CoreMemDesign.startState`: no input changes at time zero), and the retired
refusal's condition stays a coarse detector (`Schedule:input-edge`); the
default-override write is a §4.7 preemption obligation.  Status "not
established"; no longer a load-time refusal.  Simulator rows:
harness/sv/cases2.json `issue13_comb_default_override_e`.  Restated pin: before the change
`instantiateE2` refused with `Event:time-zero: 4.7/9.2.2.2.2: ...`; the
retained pre-change route still does. -/
#guard match PDesign.instantiateE2 wall.pdesign [] (PDesign.surfaceFuel []) with
  | .ok E => (E.scheduleObligations.map fun o => (o.kind, o.signal)) == []
  -- Round 5: no obligation.  The always_comb's write window is read only by the flop,
  -- which runs on the clock's own step, never in a round with the comb (E3).
  | _ => false
#guard match PDesign.instantiateCoreMemFromRefusing { int32 := true, exactLoops := true }
    wall.pdesign [] (PDesign.surfaceFuel []) with
  | .unsupported msg => msg.contains "Event:time-zero" && msg.contains "4.7/9.2.2.2.2"
  | _ => false
end Examples.«system-verilog».sem2.comb_default_override_e
