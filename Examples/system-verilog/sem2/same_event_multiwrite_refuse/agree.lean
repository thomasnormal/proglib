/- Canonical-E refusal for same-event multiple writers under IEEE 1800-2023 §§4.7 and 10.4.1. -/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.same_event_multiwrite_refuse
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 same_event_multiwrite_refuse from "Examples/system-verilog/sem2/same_event_multiwrite_refuse/same_event_multiwrite_refuse.sv.json"
def refused : Bool :=
  match PDesign.instantiateE2 same_event_multiwrite_refuse.pdesign [] (PDesign.surfaceFuel []) with
  | .unsupported msg => msg.startsWith "Event:multiple-write"
  | _ => false
#guard refused
end Examples.«system-verilog».sem2.same_event_multiwrite_refuse
