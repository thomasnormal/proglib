import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.schedule_preemptive_refuse_e

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 wall from
  "Examples/system-verilog/sem2/schedule_preemptive_refuse_e/schedule_preemptive_refuse_e.sv.json"

/-! Canonical E2 admits the source-shaped process. The retained E0 route keeps
    the conservative §4.7 refusal, so this fixture records the differential
    boundary without selecting one simulator's scheduling choice. -/
def refusing : Res CoreMemDesign :=
  PDesign.instantiateCoreMemFromRefusing { int32 := true, exactLoops := true }
    wall.pdesign [] (PDesign.surfaceFuel [])

#guard match wall.e with
  | .ok E => E.scheduleObligations == []
  | _ => false
#guard match refusing with
  | .unsupported msg => msg.startsWith "Schedule:preemptive"
  | _ => false

end Examples.«system-verilog».sem2.schedule_preemptive_refuse_e
