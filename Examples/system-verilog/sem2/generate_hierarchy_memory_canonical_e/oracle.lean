import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.HierarchyCoreMem
open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 generateHierarchyMemory
  from "Examples/system-verilog/sem2/generate_hierarchy_memory_canonical_e/generate_hierarchy_memory_canonical_e.sv.json"

def refusal : String := "genvar 'g' of generate block 'gen' is unbound"

def main : IO Unit :=
  let result := match PDesign.instantiateE2H generateHierarchyMemory.pdesign generateHierarchyMemory.plib [1, 4] with
    | .unsupported msg => s!"E REFUSAL {msg}"
    | .ok _ => "E ADMITTED"
    | .timeout => "E TIMEOUT"
  IO.println result
