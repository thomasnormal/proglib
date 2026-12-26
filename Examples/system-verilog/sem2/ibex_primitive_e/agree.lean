import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.ibex_primitive_e
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 ibexPrimitive from
  "Examples/system-verilog/sem2/ibex_primitive_e/ibex_primitive_e.sv.json"
private def stimuli : List SvState :=
  [[("left", LVec.lit "0"), ("right", LVec.lit "0")],
   [("left", LVec.lit "0"), ("right", LVec.lit "1")],
   [("left", LVec.lit "1"), ("right", LVec.lit "0")],
   [("left", LVec.lit "1"), ("right", LVec.lit "1")],
   [("left", LVec.lit "x"), ("right", LVec.lit "0")],
   [("left", LVec.lit "z"), ("right", LVec.lit "1")],
   [("left", LVec.lit "x"), ("right", LVec.lit "z")]]
def outputs : Res (List String) := do
  let d ← ibexPrimitive.e
  let rows ← runCoreMemRows d d.initial stimuli
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view d s) "result")
#guard match outputs with
  | .unsupported msg =>
      msg == "E memory route does not yet admit module member 'PrimitiveInstanceSymbol:non-net-output' (gate(result, left, right))"
  | _ => false
end Examples.«system-verilog».sem2.ibex_primitive_e
