import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.HierarchyCoreMem
namespace Examples.«system-verilog».sem2.generate_hierarchy_memory_canonical_e
open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 generateHierarchyMemory
  from "Examples/system-verilog/sem2/generate_hierarchy_memory_canonical_e/generate_hierarchy_memory_canonical_e.sv.json"

def refusal : String := "genvar 'g' of generate block 'gen' is unbound"

#guard match PDesign.instantiateE2H generateHierarchyMemory.pdesign generateHierarchyMemory.plib [1, 4] with
  | .unsupported msg => msg == refusal
  | .ok _ | .timeout => false

end Examples.«system-verilog».sem2.generate_hierarchy_memory_canonical_e
