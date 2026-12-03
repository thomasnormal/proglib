import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.primitive_gate_w7.agree
open LeanModels.Sv
load_design_sv2 primitiveGateW7 from "Examples/system-verilog/sem2/primitive_gate_w7/primitive_gate_w7.sv.json"
#guard match primitiveGateW7.pdesign.primitives with
  | [p, q] => p.op == "nand" && q.op == "nor"
  | _ => false
#guard match LeanModels.Sv.Kernel.PDesign.instantiateCoreMem primitiveGateW7.pdesign [] with
  | .ok E => E.processes.toList.any (fun p => match p with
      | .primitive op _ _ => op == "nand" || op == "nor"
      | _ => false)
  | _ => false
end Examples.«system-verilog».sem2.primitive_gate_w7.agree
