import LeanModels.Sv.Ingest2
import LeanModels.Sv.MemCycle
namespace Examples.«system-verilog».sem2.n3_nest3b.agree
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 n3_nest3b from "Examples/system-verilog/sem2/n3_nest3b/n3_nest3b.sv.json"
def refusal : Res (List SvState) := do
  let d ← instantiateMem2 n3_nest3b.pdesign []
  runMem2 d 2000 [[("d", LVec.ofNat 4 10)]]
#guard match refusal with
  | .unsupported msg => msg.contains "AssignmentExpression:target"
  | _ => false
end Examples.«system-verilog».sem2.n3_nest3b.agree
