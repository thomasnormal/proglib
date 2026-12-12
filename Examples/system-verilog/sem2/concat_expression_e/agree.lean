import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.concat_expression_e
open LeanModels.Sv
open LeanModels.Sv.Kernel
load_design_sv2 concatExpression
  from "Examples/system-verilog/sem2/concat_expression_e/concat_expression_e.sv.json"
def stimulus : List SvState :=
  [[("a", LVec.ofNat 2 0), ("b", LVec.ofNat 1 0), ("c", LVec.ofNat 3 0)],
   [("a", LVec.ofNat 2 2), ("b", LVec.ofNat 1 1), ("c", LVec.ofNat 3 5)],
   [("a", LVec.lit "xx"), ("b", LVec.lit "x"), ("c", LVec.lit "xxx")],
   [("a", LVec.lit "zz"), ("b", LVec.lit "z"), ("c", LVec.lit "zzz")]]
def runWall : Res (List String) := do
  let d ← concatExpression.e
  let rows ← runCoreMemRows d d.initial stimulus
  .ok (rows.map (fun s => SvState.showSignal (CoreMemState.view d s) "y"))
#guard runWall == .ok ["000000", "101101", "xxxxxx", "zzzzzz"]
end Examples.«system-verilog».sem2.concat_expression_e
