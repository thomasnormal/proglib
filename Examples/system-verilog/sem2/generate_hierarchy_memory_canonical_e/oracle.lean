import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.HierarchyCoreMem
open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 generateHierarchyMemory
  from "Examples/system-verilog/sem2/generate_hierarchy_memory_canonical_e/generate_hierarchy_memory_canonical_e.sv.json"

def main : IO Unit :=
  let result := match PDesign.instantiateE2H generateHierarchyMemory.pdesign generateHierarchyMemory.plib [1, 4] with
    | .ok d =>
        let q := SvState.showSignal (CoreMemState.view d d.initial) "q0"
        s!"E VALUE q={q}"
    | .unsupported msg => s!"E REFUSAL {msg}"
    | .timeout => "E TIMEOUT"
  IO.println result
