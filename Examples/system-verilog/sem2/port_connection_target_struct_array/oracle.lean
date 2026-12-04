import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.HierarchyCoreMem
open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 registerParent
  from "Examples/system-verilog/sem2/port_connection_target_struct_array/port_connection_target_struct_array.sv.json"

def refusal : String := "decl 'state': unrecoverable packed dimensions"

def main : IO Unit :=
  let result := match PDesign.instantiateE2H registerParent.pdesign registerParent.plib [] with
    | .unsupported msg => s!"E REFUSAL {msg}"
    | .ok _ => "E ADMITTED"
    | .timeout => "E TIMEOUT"
  IO.println result
