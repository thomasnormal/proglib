import LeanModels.Sv.Ingest2
import LeanModels.Sv.MemCycle
namespace Examples.«system-verilog».sem2.n3_nest16b.agree
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 n3_nest16b from "Examples/system-verilog/sem2/n3_nest16b/n3_nest16b.sv.json"
def refusal : Res (List SvState) := do
  let d ← instantiateMem2 n3_nest16b.pdesign []
  runMem2 d 2000 [[("d", LVec.ofNat 4 10)]]
#guard match refusal with
  | .unsupported msg => msg.contains "AssignmentExpression:target"
  | _ => false
end Examples.«system-verilog».sem2.n3_nest16b.agree
