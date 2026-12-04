import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.HierarchyCoreMem

namespace Examples.«system-verilog».sem2.unpacked_port_parameterized_canonical_e
open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 unpackedPortParameterized
  from "Examples/system-verilog/sem2/unpacked_port_parameterized_canonical_e/unpacked_port_parameterized_canonical_e.sv.json"

def refusal : String := "decl 'data': unpacked array storage outside E (UnpackedDecl:memory)"

#guard match PDesign.instantiateE2H unpackedPortParameterized.pdesign unpackedPortParameterized.plib [4, 2] with
  | .unsupported msg => msg == refusal
  | .ok _ | .timeout => false

end Examples.«system-verilog».sem2.unpacked_port_parameterized_canonical_e
