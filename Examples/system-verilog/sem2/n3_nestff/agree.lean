import LeanModels.Sv.Ingest2
import LeanModels.Sv.MemCycle
namespace Examples.«system-verilog».sem2.n3_nestff.agree
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 n3_nestff from "Examples/system-verilog/sem2/n3_nestff/n3_nestff.sv.json"
def refusal : Res (List SvState) := do
  let d ← instantiateMem2 n3_nestff.pdesign []
  runMem2 d 2000 [[("clk", LVec.ofNat 1 0), ("d", LVec.ofNat 4 10)], [("clk", LVec.ofNat 1 1), ("d", LVec.ofNat 4 3)]]
#guard match refusal with
  | .unsupported msg => msg.contains "AssignmentExpression:target"
  | _ => false
end Examples.«system-verilog».sem2.n3_nestff.agree
