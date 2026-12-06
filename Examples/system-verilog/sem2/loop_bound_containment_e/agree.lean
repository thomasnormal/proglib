import LeanModels.Sv.Ingest2
import LeanModels.Sv.SeqCycle
open LeanModels.Sv LeanModels.Sv.Kernel
namespace Examples.«system-verilog».sem2.loop_bound_containment_e
load_design_sv2 loopBoundContainment from
  "Examples/system-verilog/sem2/loop_bound_containment_e/loop_bound_containment.sv.json"

def initialOutcome : Res CoreMemState → Nat
  | .ok _ => 0
  | .timeout => 1
  | .unsupported _ => 2

#guard match loopBoundContainment.e 0 200 with
  | .ok E => E.env.exactLoops && initialOutcome E.initialState == 2
  | _ => false
#guard match loopBoundContainment.e 1 200 with
  | .ok E => E.env.exactLoops && initialOutcome E.initialState == 2
  | _ => false
#guard match loopBoundContainment.e 2 200 with
  | .ok E => E.env.exactLoops && initialOutcome E.initialState == 2
  | _ => false
#guard match loopBoundContainment.e 3 200 with
  | .ok E => E.env.exactLoops && initialOutcome E.initialState == 2
  | _ => false
#guard match loopBoundContainment.e 4 200 with
  | .ok E => E.env.exactLoops && initialOutcome E.initialState == 2
  | _ => false
#guard match loopBoundContainment.e 5 200 with
  | .ok E => E.env.exactLoops && initialOutcome E.initialState == 2
  | _ => false
#guard match loopBoundContainment.e 6 200 with
  | .ok E => E.env.exactLoops && initialOutcome E.initialState == 2
  | _ => false
#guard match loopBoundContainment.e 7 200 with
  | .ok E => E.env.exactLoops && initialOutcome E.initialState == 2
  | _ => false
end Examples.«system-verilog».sem2.loop_bound_containment_e
