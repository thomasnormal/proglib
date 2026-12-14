import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.param_dep_width_cast_runtime
open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 paramDepWidthCastRuntime
  from "Examples/system-verilog/sem2/param_dep_width_cast_runtime/param_dep_width_cast_runtime.sv.json"

#guard match paramDepWidthCastRuntime.e 8 4 with
  | .ok d => match runCoreMemRows d d.initial
      [[("i_idx", LVec.ofNat 3 0), ("i_off", LVec.ofNat 2 0)],
       [("i_idx", LVec.ofNat 3 1), ("i_off", LVec.ofNat 2 2)],
       [("i_idx", LVec.ofNat 3 3), ("i_off", LVec.ofNat 2 1)],
       [("i_idx", LVec.lit "x01"), ("i_off", LVec.lit "1z")]] with
      | .unsupported msg => msg.contains "ConversionExpression:parameter-dependent-width"
      | _ => false
  | _ => false

end Examples.«system-verilog».sem2.param_dep_width_cast_runtime
