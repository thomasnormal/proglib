/- Canonical-E refusal for two same-edge plain-always NBA writers of one scalar under
   IEEE 1800-2023 §§4.7 and 10.4.1. -/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.multiple_always_assigns_refuse
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 multiple_always_assigns_refuse from "Examples/system-verilog/sem2/multiple_always_assigns_refuse/multiple_always_assigns_refuse.sv.json"
def refused : Bool :=
  match PDesign.instantiateE2 multiple_always_assigns_refuse.pdesign [] (PDesign.surfaceFuel []) with
  | .unsupported msg => msg.startsWith "Event:multiple-write"
  | _ => false
#guard refused
end Examples.«system-verilog».sem2.multiple_always_assigns_refuse
