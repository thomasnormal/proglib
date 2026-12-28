import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.HierarchyCoreMem
namespace Examples.«system-verilog».sem2.w15_hier_mem_e
open LeanModels.Sv LeanModels.Sv.Kernel
set_option maxRecDepth 100000 in
load_design_sv2 w15HierMem from
  "Examples/system-verilog/sem2/w15_hier_mem_e/w15_hier_mem_e.sv.json"
def design : Res CoreMemDesign :=
  CoreMemDesign.ofHierarchy w15HierMem.pdesign w15HierMem.plib [8, 4]
def expected : String :=
  "decl 'mem_q': unpacked array storage outside E (UnpackedDecl:memory)"
#guard match design with
  | .ok _ => true
  | .unsupported _ | .timeout => false
end Examples.«system-verilog».sem2.w15_hier_mem_e
