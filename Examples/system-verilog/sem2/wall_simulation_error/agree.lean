import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.wall_simulation_error
open LeanModels.Sv
open LeanModels.Sv.Kernel
load_design_sv2 wallSimulationError from "Examples/system-verilog/sem2/wall_simulation_error/wall_simulation_error.sv.json"
#guard wallSimulationError.pdesign.processes.length == 1
#guard match wallSimulationError.e with
  | .ok d => d.simulationSeverityStatus == some "STATUS simulation-only severity checks present (IEEE 1800-2023 §20.10)"
  | _ => false
#guard match wallSimulationError.e with
  | .ok d => d.processes.toList.any (fun p => match p with
      | .edge { body := .block [.ifStmt _ (.unsupported "SysCall:$error" _) _], .. } => true
      | _ => false)
  | _ => false
private def stimulus : List SvState :=
  [[("clk", LVec.ofLogic .l0), ("fire", LVec.ofLogic .l0)],
   [("clk", LVec.ofLogic .l1), ("fire", LVec.ofLogic .l1)],
   [("clk", LVec.ofLogic .l0), ("fire", LVec.ofLogic .lx)],
   [("clk", LVec.ofLogic .l1), ("fire", LVec.ofLogic .l1)]]
def outputs : Res (List Nat) := do
  let d ← wallSimulationError.e
  let rows ← runCoreMemRows d d.initial stimulus
  .ok (rows.map fun _ => 0)
#guard outputs == .ok [0, 0, 0, 0]
end Examples.«system-verilog».sem2.wall_simulation_error
