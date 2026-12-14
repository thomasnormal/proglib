import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.memory_operand_cast_refuse_e
open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 memoryOperandCastRefuse from
  "Examples/system-verilog/sem2/memory_operand_cast_refuse_e/memory_operand_cast_refuse_e.sv.json"

def initialResult : Res String := do
  let d ← memoryOperandCastRefuse.e
  let st ← d.initialState
  .ok (SvState.showSignal (CoreMemState.view d st) "y")

#guard initialResult == .unsupported "ConversionExpression:width"

end Examples.«system-verilog».sem2.memory_operand_cast_refuse_e
