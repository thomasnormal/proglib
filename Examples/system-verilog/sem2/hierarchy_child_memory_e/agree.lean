/- Child unpacked memories use the native hierarchy memory state, including
   separate instances and generated instances. IEEE 1800-2023 §§7.4.5, 9.4.2,
   23.3.3 and 27.4. -/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.HierarchyCoreMem
namespace Examples.«system-verilog».sem2.hierarchy_child_memory_e.agree
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 hierarchyChildMemory from
  "Examples/system-verilog/sem2/hierarchy_child_memory_e/hierarchy_child_memory_e.sv.json"
#guard match PDesign.instantiateE2H hierarchyChildMemory.pdesign hierarchyChildMemory.plib [8, 4] with
  | .ok d => d.memories.size == 4
  | .timeout | .unsupported _ => false

def outputs : IO Unit := do
  let d ← match PDesign.instantiateE2H hierarchyChildMemory.pdesign hierarchyChildMemory.plib [8, 4] with
    | .ok d => pure d
    | .timeout => throw (IO.userError "instantiate timeout")
    | .unsupported e => throw (IO.userError e)
  match runCoreMemRows d d.initial
      [[("clk", LVec.lit "0"), ("d0", LVec.lit "00000000"), ("d1", LVec.lit "00000000"), ("dgen", LVec.lit "00")],
       [("clk", LVec.lit "1"), ("d0", LVec.lit "10100101"), ("d1", LVec.lit "01011010"), ("dgen", LVec.lit "01")],
       [("clk", LVec.lit "0"), ("d0", LVec.lit "01011010"), ("d1", LVec.lit "10100101"), ("dgen", LVec.lit "10")],
       [("clk", LVec.lit "1"), ("d0", LVec.lit "01011010"), ("d1", LVec.lit "10100101"), ("dgen", LVec.lit "11")]] with
  | .ok states => states.forM (fun s => do
      IO.println (SvState.showSignal (CoreMemState.view d s) "q0")
      IO.println (SvState.showSignal (CoreMemState.view d s) "q1")
      IO.println (SvState.showSignal (CoreMemState.view d s) "qgen"))
  | .timeout => throw (IO.userError "run timeout")
  | .unsupported e => throw (IO.userError e)
#eval outputs
end Examples.«system-verilog».sem2.hierarchy_child_memory_e.agree
