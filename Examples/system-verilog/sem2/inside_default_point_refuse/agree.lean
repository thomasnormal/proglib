import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.inside_default_point_refuse
open LeanModels.Sv
open LeanModels.Sv.Kernel
load_design_sv2 insideDefaultPointRefuse
  from "Examples/system-verilog/sem2/inside_default_point_refuse/inside_default_point_refuse.sv.json"
def stimulus : List SvState :=
  [[("value", LVec.ofNat 4 0)], [("value", LVec.ofNat 4 1)],
   [("value", LVec.ofNat 4 2)], [("value", LVec.lit "xxxx")]]
def runWall : Res (List String) := do
  let d ← insideDefaultPointRefuse.e 4
  let rows ← runCoreMemRows d d.initial stimulus
  .ok (rows.map (fun s => SvState.showSignal (CoreMemState.view d s) "hit"))
#guard match runWall with
  | .unsupported msg => msg.contains "InsideExpression:default-point"
  | _ => false
end Examples.«system-verilog».sem2.inside_default_point_refuse
