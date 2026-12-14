/- Canonical-E refusal for a loop header that crosses the exact signed-32-bit
`int` boundary, under IEEE 1800-2023 §§5.7.1 and 6.11. -/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.int32_boundary_loop_refuse
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 int32BoundaryLoop from
  "Examples/system-verilog/sem2/int32_boundary_loop_refuse/int32_boundary_loop_refuse.sv.json"

def refusal : Res Kernel.CoreMemState := do
  let d ← int32BoundaryLoop.e
  d.initialState

#guard match refusal with
  | .unsupported msg => msg.startsWith "ForLoopStatement: int32 range:"
  | _ => false
end Examples.«system-verilog».sem2.int32_boundary_loop_refuse
