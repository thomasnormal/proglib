import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.HierarchyCoreMem

namespace Examples.«system-verilog».sem2.port_connection_target_struct_array.agree
open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 registerParent
  from "Examples/system-verilog/sem2/port_connection_target_struct_array/port_connection_target_struct_array.sv.json"

def refusal : String := "decl 'state': unrecoverable packed dimensions"

#guard match PDesign.instantiateE2H registerParent.pdesign registerParent.plib [] with
  | .unsupported msg => msg == refusal
  | .ok _ | .timeout => false

end Examples.«system-verilog».sem2.port_connection_target_struct_array.agree
