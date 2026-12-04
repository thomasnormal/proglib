import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.child_hierarchy_e
open LeanModels.Sv
open LeanModels.Sv.Kernel

set_option maxRecDepth 100000 in
load_design_sv2 childHierarchy from
  "Examples/system-verilog/sem2/child_hierarchy_e/child_hierarchy_e.sv.json"

def stimuli : List SvState :=
  [[("a", LVec.ofLogic .l0)], [("a", LVec.ofLogic .l1)],
   [("a", LVec.ofLogic .lx)], [("a", LVec.ofLogic .lz)]]

def outputs : Res (List String) := do
  let d ← childHierarchy.e
  let rows ← runCoreMemRows d d.initial stimuli
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view d s) "y")

#guard match childHierarchy.e with
  | .ok d => d.memories.size == 0
  | _ => false
#guard outputs == .ok ["0", "1", "x", "z"]

end Examples.«system-verilog».sem2.child_hierarchy_e
