import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.runtime_param_width_cast_refuse
open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 runtimeParamWidthCastRefuse
  from "Examples/system-verilog/sem2/runtime_param_width_cast_refuse/runtime_param_width_cast_refuse.sv.json"

def refuses (w : Nat) : Bool :=
  match runtimeParamWidthCastRefuse.e w with
  | .ok d => match runCoreMemRows d d.initial [[("i_off", LVec.ofNat 8 5)]] with
      | .unsupported msg => msg.contains "ConversionExpression:parameter-dependent-width"
      | _ => false
  | _ => false

#guard refuses 2
#guard refuses 3
#guard refuses 8

end Examples.«system-verilog».sem2.runtime_param_width_cast_refuse
