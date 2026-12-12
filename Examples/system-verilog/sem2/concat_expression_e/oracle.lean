import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
open LeanModels.Sv
open LeanModels.Sv.Kernel
load_design_sv2 concatExpression
  from "Examples/system-verilog/sem2/concat_expression_e/concat_expression_e.sv.json"
def stimulus : List SvState :=
  [[("a", LVec.ofNat 2 0), ("b", LVec.ofNat 1 0), ("c", LVec.ofNat 3 0)],
   [("a", LVec.ofNat 2 2), ("b", LVec.ofNat 1 1), ("c", LVec.ofNat 3 5)],
   [("a", LVec.lit "xx"), ("b", LVec.lit "x"), ("c", LVec.lit "xxx")],
   [("a", LVec.lit "zz"), ("b", LVec.lit "z"), ("c", LVec.lit "zzz")]]
def main : IO Unit := do
  match concatExpression.e with
  | .ok d => match runCoreMemRows d d.initial stimulus with
    | .ok rows => rows.forM fun s =>
        let y := SvState.showSignal (CoreMemState.view d s) "y"
        IO.println s!"ROW {y}"
    | .timeout => throw (IO.userError "E timed out")
    | .unsupported msg => throw (IO.userError msg)
  | .timeout => throw (IO.userError "E elaboration timed out")
  | .unsupported msg => throw (IO.userError msg)
