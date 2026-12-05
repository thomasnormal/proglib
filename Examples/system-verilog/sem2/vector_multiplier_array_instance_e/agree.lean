import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.vector_multiplier_array_instance_e
open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 p from
  "Examples/system-verilog/sem2/vector_multiplier_array_instance_e/vector_multiplier_array_instance_e.sv.json"

def refusal : String := "decl 'a': unpacked array storage outside E (UnpackedDecl:memory)"

#guard p.pdesign.others == []
#guard match p.e 8 2 with
  | .unsupported message => message == refusal
  | .ok _ | .timeout => false

end Examples.«system-verilog».sem2.vector_multiplier_array_instance_e
