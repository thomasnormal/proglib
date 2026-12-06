import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.primitive_gate_w7.agree
open LeanModels.Sv
open LeanModels.Sv.Kernel
load_design_sv2 primitiveGateW7 from "Examples/system-verilog/sem2/primitive_gate_w7/primitive_gate_w7.sv.json"
#guard match primitiveGateW7.pdesign.primitives with
  | [p, q] => p.op == "nand" && q.op == "nor"
  | _ => false
#guard match LeanModels.Sv.Kernel.PDesign.instantiateCoreMem primitiveGateW7.pdesign [] with
  | .ok E => E.processes.toList.any (fun p => match p with
      | .primitive op _ _ => op == "nand" || op == "nor"
      | _ => false)
  | _ => false
def outputs : Res (List String) := do
  let d ← primitiveGateW7.e
  let rows ← runCoreMemRows d d.initial [
    [("a", LVec.ofNat 1 0), ("b", LVec.ofNat 1 0)],
    [("a", LVec.ofNat 1 0), ("b", LVec.ofNat 1 1)],
    [("a", LVec.ofNat 1 1), ("b", LVec.ofNat 1 0)],
    [("a", LVec.ofNat 1 1), ("b", LVec.ofNat 1 1)],
    [("a", LVec.lit "x"), ("b", LVec.ofNat 1 0)],
    [("a", LVec.lit "z"), ("b", LVec.ofNat 1 1)],
    [("a", LVec.lit "x"), ("b", LVec.lit "z")]]
  .ok (rows.map fun s =>
    s!"{SvState.showSignal (CoreMemState.view d s) "y"}{SvState.showSignal (CoreMemState.view d s) "z"}")
#guard outputs == .ok ["11", "10", "10", "00", "1x", "x0", "xx"]
end Examples.«system-verilog».sem2.primitive_gate_w7.agree
