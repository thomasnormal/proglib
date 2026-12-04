import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.param_cast_signal_refuse
open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 paramCastSignalRefuse
  from "Examples/system-verilog/sem2/param_cast_signal_refuse/param_cast_signal_refuse.sv.json"

#guard match paramCastSignalRefuse.e 1 with
  | .ok d => match runCoreMemRows d d.initial [[("x", LVec.ofNat 8 0xa5)]] with
      | .unsupported msg => msg.contains "ConversionExpression:parameter-dependent-width"
      | _ => false
  | _ => false
#guard match paramCastSignalRefuse.e 4 with
  | .ok d => match runCoreMemRows d d.initial [[("x", LVec.ofNat 8 0xa5)]] with
      | .unsupported msg => msg.contains "ConversionExpression:parameter-dependent-width"
      | _ => false
  | _ => false

end Examples.«system-verilog».sem2.param_cast_signal_refuse
