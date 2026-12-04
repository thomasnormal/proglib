/-
Step 10 source evidence for a mixed E slot: two source-shaped `always_comb`
processes sit beside one NBA-only `always_ff`. Canonical E settles both comb
stages before and after the edge commit, preserving the source process shapes.
-/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.SeqProfile
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.mixed_core_step10.agree

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 mixedCoreStep10
  from "Examples/system-verilog/sem2/mixed_core_step10/mixed_core_step10.sv.json"

def refusal : String :=
  "Event:time-zero: 4.7/9.2.2.2.2: input edge 'clk' can race the mandatory always_comb time-zero activation; canonical E refuses the unresolved startup ordering"

#guard mixedCoreStep10.pdesign.others == []
#guard !mixedCoreStep10.sem.hasUnsupported
#guard mixedCoreStep10.sem.ffMixedProfileB == true
#guard mixedCoreStep10.sem.ffOnlyProfileB == false
#guard mixedCoreStep10.sem.processes.size == 3
#guard match mixedCoreStep10.sem.processes.toList with
  | [.alwaysComb _, .alwaysComb _, .alwaysFF "clk" _] => true
  | _ => false

def outputs : Res (List String) := do
  let d ← PDesign.instantiateCoreMem mixedCoreStep10.pdesign []
  let st ← d.initialState
  let rows ← runCoreMemRows d st [
    [("clk", LVec.ofNat 1 0), ("en", LVec.ofNat 1 1), ("d", LVec.ofNat 4 3)],
    [("clk", LVec.ofNat 1 1), ("en", LVec.ofNat 1 1), ("d", LVec.ofNat 4 3)],
    [("clk", LVec.ofNat 1 0), ("en", LVec.ofNat 1 0), ("d", LVec.ofNat 4 10)],
    [("clk", LVec.ofNat 1 1), ("en", LVec.ofNat 1 0), ("d", LVec.ofNat 4 10)],
    [("clk", LVec.ofNat 1 0), ("en", LVec.ofNat 1 1), ("d", LVec.lit "x101")],
    [("clk", LVec.ofNat 1 1), ("en", LVec.ofNat 1 1), ("d", LVec.lit "x101")],
    [("clk", LVec.ofNat 1 0), ("en", LVec.ofNat 1 0), ("d", LVec.lit "z000")],
    [("clk", LVec.ofNat 1 1), ("en", LVec.ofNat 1 0), ("d", LVec.lit "z000")]]
  .ok (([SvState.showSignal (CoreMemState.view d st) "q" ++ " " ++
      SvState.showSignal (CoreMemState.view d st) "n" ++ " " ++
      SvState.showSignal (CoreMemState.view d st) "post"] ++
    rows.map fun s =>
      SvState.showSignal (CoreMemState.view d s) "q" ++ " " ++
      SvState.showSignal (CoreMemState.view d s) "n" ++ " " ++
      SvState.showSignal (CoreMemState.view d s) "post"))

#guard match outputs with
  | .unsupported msg => msg == refusal
  | .ok _ | .timeout => false

end Examples.«system-verilog».sem2.mixed_core_step10.agree
