import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.always_comb_memory_canonical_e
open LeanModels.Sv
open LeanModels.Sv.Kernel
load_design_sv2 alwaysCombMemory from
  "Examples/system-verilog/sem2/always_comb_memory_canonical_e/always_comb_memory_canonical_e.sv.json"

def refusal : String :=
  "Event:time-zero: 4.7/9.2.2.2.2: input edge 'clk' can race the mandatory always_comb time-zero activation; canonical E refuses the unresolved startup ordering"

#guard match PDesign.instantiateCoreMem alwaysCombMemory.pdesign [4] with
  | .unsupported msg => msg == refusal
  | .ok _ | .timeout => false

private def stimulus : List SvState :=
  [[("clk", LVec.ofNat 1 0), ("en", LVec.ofNat 1 0), ("d", LVec.ofNat 4 0)],
   [("clk", LVec.ofNat 1 1), ("en", LVec.ofNat 1 0), ("d", LVec.ofNat 4 5)],
   [("clk", LVec.ofNat 1 0), ("en", LVec.ofNat 1 1), ("d", LVec.ofNat 4 9)],
   [("clk", LVec.ofNat 1 0), ("en", LVec.ofNat 1 0), ("d", LVec.ofNat 4 9)]]

def outputs : Res (List String) := do
  let d ← PDesign.instantiateCoreMem alwaysCombMemory.pdesign [4]
  let initial ← d.initialState
  let rows ← runCoreMemRows d initial stimulus
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view d s) "q")

#guard match outputs with
  | .unsupported msg => msg == refusal
  | .ok _ | .timeout => false

#print axioms CoreMemDesign.step
end Examples.«system-verilog».sem2.always_comb_memory_canonical_e
