import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.generate_localparam_e

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 generateLocalparam
  from "Examples/system-verilog/sem2/generate_localparam_e/generate_localparam_e.sv.json"

#guard generateLocalparam.pdesign.others == []

#guard match PDesign.instantiateE2 generateLocalparam.pdesign [1] (PDesign.surfaceFuel []) with
  | .unsupported msg =>
      msg == "unsupported node 'Syntax:Identifier:unresolved' in a constant context"
  | _ => false

#guard match PDesign.instantiateE2 generateLocalparam.pdesign [2] (PDesign.surfaceFuel []) with
  | .unsupported msg =>
      msg == "Event:multiple-write: 4.7/10.4.1: same-event processes write the same variable; the standard leaves the update order open and canonical E refuses the race"
  | _ => false

end Examples.«system-verilog».sem2.generate_localparam_e
