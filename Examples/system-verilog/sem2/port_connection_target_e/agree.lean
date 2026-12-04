/- Canonical-E aggregate output port target receipt for IEEE 1800-2023 §23.2.2. -/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.HierarchyCoreMem
namespace Examples.«system-verilog».sem2.port_connection_target_e.agree
open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 portConnectionTarget
  from "Examples/system-verilog/sem2/port_connection_target_e/port_connection_target_e.sv.json"

def refusal : String := "decl 'state': unrecoverable packed dimensions"

#guard match PDesign.instantiateE2H portConnectionTarget.pdesign portConnectionTarget.plib [] with
  | .unsupported msg => msg == refusal
  | .ok _ | .timeout => false

end Examples.«system-verilog».sem2.port_connection_target_e.agree
