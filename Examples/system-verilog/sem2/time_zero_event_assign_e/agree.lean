/-
Canonical-E receipt for a continuous-assignment-driven time-zero event source.
IEEE 1800-2023 §§4.7 and 9.4.2 leave the ordering between the driver update and
the first edge wait open; canonical E records it as an open schedule obligation
(a load-time refusal before issue 13).
-/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.time_zero_event_assign_e
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 gclk from "Examples/system-verilog/sem2/time_zero_event_assign_e/event_assign_gclk.sv.json"
load_design_sv2 gclk2 from "Examples/system-verilog/sem2/time_zero_event_assign_e/event_assign_gclk2.sv.json"
/-! Issue 13 (2026-11-30): a design-internal event source written at time zero
is an open schedule obligation (status "not established"), no longer a
load-time refusal.  Restated pins: before the change `instantiateCoreMem`
refused both source orders with the `4.7/9.4.2` message; the retained
pre-change route still does. -/
#guard match PDesign.instantiateCoreMem gclk.pdesign [] with
  | .ok E => (E.scheduleObligations.map fun o => (o.kind, o.signal)) == [("Event:time-zero", "g")]
  | _ => false
#guard match PDesign.instantiateCoreMem gclk2.pdesign [] with
  | .ok E => (E.scheduleObligations.map fun o => (o.kind, o.signal)) ==
      [("Event:time-zero", "g"), ("Schedule:time-zero-order", "b")]
  | _ => false
#guard match PDesign.instantiateCoreMemFromRefusing { int32 := true, exactLoops := true }
    gclk.pdesign [] with
  | .unsupported msg => msg.contains "4.7/9.4.2"
  | _ => false
#guard match PDesign.instantiateCoreMemFromRefusing { int32 := true, exactLoops := true }
    gclk2.pdesign [] with
  | .unsupported msg => msg.contains "4.7/9.4.2"
  | _ => false
end Examples.«system-verilog».sem2.time_zero_event_assign_e
