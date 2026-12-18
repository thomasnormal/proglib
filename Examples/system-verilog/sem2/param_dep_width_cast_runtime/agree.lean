import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.param_dep_width_cast_runtime
open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 paramDepWidthCastRuntime
  from "Examples/system-verilog/sem2/param_dep_width_cast_runtime/param_dep_width_cast_runtime.sv.json"

def outputs : Res (List String) := do
  let d ← paramDepWidthCastRuntime.e 8 4
  let rows ← runCoreMemRows d d.initial
    [[("i_idx", LVec.ofNat 3 0), ("i_off", LVec.ofNat 2 0)],
     [("i_idx", LVec.ofNat 3 1), ("i_off", LVec.ofNat 2 2)],
     [("i_idx", LVec.ofNat 3 3), ("i_off", LVec.ofNat 2 1)],
     [("i_idx", LVec.lit "x01"), ("i_off", LVec.lit "1z")]]
  pure (rows.map fun st => SvState.showSignal (CoreMemState.view d st) "o_addr")

#guard outputs == .unsupported "unsupported expression 'ConversionExpression:parameter-dependent-width'"

end Examples.«system-verilog».sem2.param_dep_width_cast_runtime
