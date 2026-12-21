import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.generate_localparam_e

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 generateLocalparam
  from "Examples/system-verilog/sem2/generate_localparam_e/generate_localparam_e.sv.json"

#guard generateLocalparam.pdesign.others == []

#guard match PDesign.instantiateE2 generateLocalparam.pdesign [1] (PDesign.surfaceFuel []) with
  | .ok _ => true
  | _ => false

#guard match PDesign.instantiateE2 generateLocalparam.pdesign [2] (PDesign.surfaceFuel []) with
  | .ok _ => true
  | _ => false

end Examples.«system-verilog».sem2.generate_localparam_e
