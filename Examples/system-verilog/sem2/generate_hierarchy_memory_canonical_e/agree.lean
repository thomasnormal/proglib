import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.HierarchyCoreMem
namespace Examples.«system-verilog».sem2.generate_hierarchy_memory_canonical_e
open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 generateHierarchyMemory
  from "Examples/system-verilog/sem2/generate_hierarchy_memory_canonical_e/generate_hierarchy_memory_canonical_e.sv.json"

#guard match PDesign.instantiateE2H generateHierarchyMemory.pdesign generateHierarchyMemory.plib [1, 4] with
  | .ok d => SvState.showSignal (CoreMemState.view d d.initial) "q0" == "xxxx"
  | .unsupported _ | .timeout => false

end Examples.«system-verilog».sem2.generate_hierarchy_memory_canonical_e
