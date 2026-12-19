import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.primitive_initial_input_refuse
open LeanModels.Sv
open LeanModels.Sv.Kernel
load_design_sv2 primitiveInitialInput from
  "Examples/system-verilog/sem2/primitive_initial_input_refuse/primitive_initial_input_refuse.sv.json"

#guard match PDesign.instantiateCoreMem primitiveInitialInput.pdesign [] with
  | .unsupported msg => msg.startsWith "Primitive:initial-input" && msg.contains "28"
  | .ok _ | .timeout => false
end Examples.«system-verilog».sem2.primitive_initial_input_refuse
