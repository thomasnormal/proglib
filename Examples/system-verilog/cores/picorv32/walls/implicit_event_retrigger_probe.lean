import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

open LeanModels.Sv
open LeanModels.Sv.Kernel

set_option maxRecDepth 100000 in
load_design_sv2 implicit_event_retrigger
  from "Examples/system-verilog/cores/picorv32/walls/implicit_event_retrigger.sv.json"

/-! This source-shaped `always @*` process is admitted at load and initial-state
construction.  Driving its input exposes the exact canonical E scheduler wall
when the body changes a signal in its own implicit sensitivity set. -/
#guard match implicit_event_retrigger.e with
  | .ok d => d.processes.size == 1
  | _ => false
#guard match implicit_event_retrigger.e with
  | .ok d => match d.initialState with
    | .ok st => match runCoreMemRows d st [[("a", LVec.ofNat 1 1)], []] with
      | .unsupported msg => msg == "ProceduralBlockSymbol:Always: implicit event process re-triggered in one active pass"
      | _ => false
    | _ => false
  | _ => false
