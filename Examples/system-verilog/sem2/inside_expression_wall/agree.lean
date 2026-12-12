import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.inside_expression_wall
open LeanModels.Sv
open LeanModels.Sv.Kernel
load_design_sv2 reproInsideForms
  from "Examples/system-verilog/sem2/inside_expression_wall/inside_expression_wall.sv.json"
def stimulus : List SvState :=
  [[("state", LVec.ofNat 2 0)], [("state", LVec.ofNat 2 1)],
   [("state", LVec.ofNat 2 2)], [("state", LVec.lit "xx")]]
def runWall : Res (List String) := do
  let d ← reproInsideForms.e
  let rows ← runCoreMemRows d d.initial stimulus
  .ok (rows.map (fun s => SvState.showSignal (CoreMemState.view d s) "y"))
#guard match runWall with
  | .unsupported msg => msg.contains "InsideExpression"
  | _ => false
end Examples.«system-verilog».sem2.inside_expression_wall
