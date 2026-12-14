import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.member_index_select_runtime_refuse

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 memberIndexSelectRuntimeRefuse from
  "Examples/system-verilog/sem2/member_index_select_runtime_refuse/member_index_select_runtime_refuse.sv.json"

def firstStep : Res Unit := do
  let d ← memberIndexSelectRuntimeRefuse.e
  let _ ← d.step d.initial []
  .ok ()

#guard match firstStep with
  | .unsupported msg => msg == "unsupported expression 'ElementSelectExpression:member-index'"
  | _ => false

end Examples.«system-verilog».sem2.member_index_select_runtime_refuse
