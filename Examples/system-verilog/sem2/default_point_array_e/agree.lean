import LeanModels.Sv.Ingest2

/-! Clean-room first-wall receipt for a fixed unpacked array in an edge process.
The canonical E route retains the edge process and its fixed-cell NBA updates,
including the three shifted cells from the source loop.  This receipt checks
the source-shaped memory design without claiming a clocked output value.
-/
namespace Examples.«system-verilog».sem2.default_point_array_e

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 defaultPointArrayE from
  "Examples/system-verilog/sem2/default_point_array_e/default_point_array_e.sv.json"

#guard defaultPointArrayE.pdesign.others == []
#guard match defaultPointArrayE.e with
  | .ok d => d.memories.size == 1
  | _ => false
#guard match defaultPointArrayE.e with
  | .ok d => d.processes.size == 2
  | _ => false
#guard match defaultPointArrayE.e with
  | .ok d => match d.processes[0]? with
    | some (LeanModels.Sv.Kernel.CoreMemProc.edge p) => p.clock == "clk"
    | _ => false
  | _ => false
#guard match defaultPointArrayE.e with
  | .ok d => match d.processes[0]? with
    | some (LeanModels.Sv.Kernel.CoreMemProc.edge p) =>
        match p.body with
        | .block [
            .nbaAssignL _ _,
            .block [.nbaAssignL _ _, .nbaAssignL _ _, .nbaAssignL _ _]] => true
        | _ => false
    | _ => false
  | _ => false
#guard match defaultPointArrayE.e with
  | .ok d => match d.processes[1]? with
    | some (LeanModels.Sv.Kernel.CoreMemProc.assign target _) => target.name == "q"
    | _ => false
  | _ => false

end Examples.«system-verilog».sem2.default_point_array_e
