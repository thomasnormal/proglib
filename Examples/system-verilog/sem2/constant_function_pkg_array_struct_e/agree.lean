import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.constant_function_pkg_array_struct_e.agree
open LeanModels.Sv LeanModels.Sv.Kernel
#guard_msgs (drop error) in
load_design_sv2 constantFunctionPkgArrayStruct from
  "Examples/system-verilog/sem2/constant_function_pkg_array_struct_e/constant_function_pkg_array_struct_e.sv.json"

def outputs : Res (List String) := do
  let d ← constantFunctionPkgArrayStruct.e
  let initial ← d.initialState
  let rows ← runCoreMemRows d initial [
    [("i_a", LVec.ofNat 4 0)], [("i_a", LVec.ofNat 4 15)],
    [("i_a", LVec.replicate 4 .lx)], [("i_a", LVec.replicate 4 .lz)]]
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view d s) "o_y")

#guard outputs == .ok ["0000", "1111", "xxxx", "zzzz"]
end Examples.«system-verilog».sem2.constant_function_pkg_array_struct_e.agree
