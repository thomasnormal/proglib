/-
Canonical-E refusal for a legacy level-event writer whose intermediate value
can be sampled by a divided clock. IEEE 1800-2023 §§4.6, 4.7, 9.2.2.2 and 9.4.2
leave the activation/update ordering open.
-/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.legacy_event_writer_race_e.agree
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 legacyEventWriter
  from "Examples/system-verilog/sem2/legacy_event_writer_race_e/legacy_event_writer_race_e.sv.json"
#guard match legacyEventWriter.pdesign.processes with
  | [.alwaysFF "clk" _, .alwaysEvent _ _, .alwaysFF "div" _] => true
  | _ => false
/-! Issue 13 (2026-11-30): the race is an open schedule obligation, not a
load-time refusal.  Restated pin: before the change `legacyEventWriter.e`
refused with `Schedule:preemptive`; the retained pre-change route still does.  One
obligation (round 5, the one definition): the pair of the level writer of `nxt` and the flop
on `div`, both woken in the round the clock's nonblocking updates of `ar` and `div` open;
the writer makes two blocking writes of `nxt`, so the flop may sample the old, the
intermediate or the new value (IEEE 1800-2023 §4.7).  Its label is `Schedule:preemptive`. -/
#guard match legacyEventWriter.e with
  | .ok E => (E.scheduleObligations.map fun o => (o.kind, o.signal)) ==
      [("Schedule:cross-step", "nxt"), ("Schedule:preemptive", "nxt")]
  | _ => false
#guard match PDesign.instantiateCoreMemFromRefusing { int32 := true, exactLoops := true }
    legacyEventWriter.pdesign [] (PDesign.surfaceFuel []) with
  | .unsupported msg => msg.startsWith "Schedule:preemptive"
  | _ => false
end Examples.«system-verilog».sem2.legacy_event_writer_race_e.agree
