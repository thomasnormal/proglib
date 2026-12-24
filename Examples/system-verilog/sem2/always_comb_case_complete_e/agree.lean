import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.always_comb_case_complete_e
open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 alwaysCombCaseComplete
  from "Examples/system-verilog/sem2/always_comb_case_complete_e/always_comb_case_complete_e.sv.json"

#guard coreMemCombSelfReadViol alwaysCombCaseComplete.pdesign.processes == none

#guard alwaysCombCaseComplete.pdesign.processes.any (fun p =>
    match p with | .alwaysComb (.block [.caseStmt .., .blockingAssign "y" (.ident "t"), _]) => true | _ => false)

private def stimulus : List SvState :=
  [[("s", LVec.ofNat 2 0), ("a", LVec.ofNat 4 1), ("b", LVec.ofNat 4 2), ("c", LVec.ofNat 4 3)],
   [("s", LVec.ofNat 2 1), ("a", LVec.ofNat 4 4), ("b", LVec.ofNat 4 5), ("c", LVec.ofNat 4 6)],
   [("s", LVec.ofNat 2 3), ("a", LVec.ofNat 4 7), ("b", LVec.ofNat 4 8), ("c", LVec.ofNat 4 9)],
   [("s", LVec.lit "x1"), ("a", LVec.lit "x001"), ("b", LVec.lit "z010"), ("c", LVec.lit "1010")]]

def outputs : Res (List String) := do
  let d ← PDesign.instantiateCoreMem alwaysCombCaseComplete.pdesign []
  let initial ← d.initialState
  let rows ← runCoreMemRows d initial stimulus
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view d s) "y")

#guard outputs == .ok ["0001", "0101", "1001", "1010"]

#print axioms CoreMemDesign.step
end Examples.«system-verilog».sem2.always_comb_case_complete_e
