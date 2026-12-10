import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.vector_slice_child_e
open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 p from
  "Examples/system-verilog/sem2/vector_slice_child_e/vector_slice_child_e.sv.json"

#guard p.pdesign.others == []
#guard match p.e 8 2 with
  | .unsupported msg => msg.startsWith "genvar 'k' of generate block 'lanes' is unbound"
  | _ => false

end Examples.«system-verilog».sem2.vector_slice_child_e
