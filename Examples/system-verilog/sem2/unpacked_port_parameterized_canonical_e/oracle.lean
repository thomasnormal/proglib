import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.HierarchyCoreMem
open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 unpackedPortParameterized
  from "Examples/system-verilog/sem2/unpacked_port_parameterized_canonical_e/unpacked_port_parameterized_canonical_e.sv.json"

def refusal : String := "decl 'data': unpacked array storage outside E (UnpackedDecl:memory)"

def main : IO Unit :=
  let result := match PDesign.instantiateE2H unpackedPortParameterized.pdesign unpackedPortParameterized.plib [4, 2] with
    | .unsupported msg => s!"E REFUSAL {msg}"
    | .ok _ => "E ADMITTED"
    | .timeout => "E TIMEOUT"
  IO.println result
