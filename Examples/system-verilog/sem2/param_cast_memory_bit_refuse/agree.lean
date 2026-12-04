import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.param_cast_memory_bit_refuse
open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 paramCastMemoryBitRefuse
  from "Examples/system-verilog/sem2/param_cast_memory_bit_refuse/param_cast_memory_bit_refuse.sv.json"

#guard match paramCastMemoryBitRefuse.e 1 with
  | .ok d => match runCoreMemRows d d.initial [[("i", LVec.ofNat 2 0)]] with
      | .unsupported msg => msg.contains "ConversionExpression:parameter-dependent-width"
      | _ => false
  | _ => false
#guard match paramCastMemoryBitRefuse.e 4 with
  | .ok d => match runCoreMemRows d d.initial [[("i", LVec.ofNat 2 0)]] with
      | .unsupported msg => msg.contains "ConversionExpression:parameter-dependent-width"
      | _ => false
  | _ => false

end Examples.«system-verilog».sem2.param_cast_memory_bit_refuse
