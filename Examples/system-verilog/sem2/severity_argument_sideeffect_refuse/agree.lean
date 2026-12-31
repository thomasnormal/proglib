import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.severity_argument_sideeffect_refuse

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 severityArgumentSideeffect
  from "Examples/system-verilog/sem2/severity_argument_sideeffect_refuse/severity_argument_sideeffect_refuse.sv.json"

/- The parser retains the argument as a structured FunctionCall node.  The
   state-changing function therefore cannot be admitted as a state-preserving
   severity task.  The ordinary route must refuse before producing a state. -/
#guard match severityArgumentSideeffect.pdesign.processes with
  | [.alwaysFF _ (.block [_, .ifStmt _ (.unsupported "SysCall:$error:side-effect" _) _])] => true
  | _ => false

private def stimulus : List SvState :=
  [[("clk", LVec.ofNat 1 0), ("fire", LVec.ofNat 1 0)],
   [("clk", LVec.ofNat 1 1), ("fire", LVec.ofNat 1 1)]]

private def outputs : Res (List CoreMemState) := do
  let d ← PDesign.instantiateCoreMem severityArgumentSideeffect.pdesign []
  let initial ← d.initialState
  runCoreMemRows d initial stimulus

#guard match outputs with
  | .unsupported msg => msg.contains "SysCall:$error:side-effect"
  | _ => false

end Examples.«system-verilog».sem2.severity_argument_sideeffect_refuse
