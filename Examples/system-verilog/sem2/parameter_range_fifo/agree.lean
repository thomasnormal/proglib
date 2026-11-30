import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
import LeanModels.Sv.MemCycle

namespace Examples.«system-verilog».sem2.parameter_range_fifo

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 parameterRangeFifo from
  "Examples/system-verilog/sem2/parameter_range_fifo/parameter_range_fifo.sv.json"

private def refuses (args : List Int) (needle : String) : Bool :=
  match parameterRangeFifo.pdesign.instantiateE2Scalar args 64 with
  | .unsupported msg => msg.contains "parameter-range" && msg.contains needle
  | _ => false

private def refusesMem (args : List Int) (needle : String) : Bool :=
  match instantiateMem2 parameterRangeFifo.pdesign args 64 with
  | .unsupported msg => msg.contains "parameter-range" && msg.contains needle
  | _ => false

#guard refuses [0, 4] "unpacked"
#guard refuses [4294967295, 4] "unpacked"
#guard refuses [4294967296, 4] "unpacked"
#guard refuses [4, 0] "packed bound"
#guard refuses [4, 4294967295] "packed bound"
#guard refuses [4, 4294967296] "packed bound"

/-! The memory-cycle entry point applies the same range gate before creating
the unpacked store or converting packed widths. -/
#guard refusesMem [0, 4] "unpacked"
#guard refusesMem [4294967295, 4] "unpacked"
#guard refusesMem [4294967296, 4] "unpacked"
#guard refusesMem [4, 0] "packed bound"
#guard refusesMem [4, 4294967295] "packed bound"
#guard refusesMem [4, 4294967296] "packed bound"

#guard match PDesign.instantiateCoreMem parameterRangeFifo.pdesign [0, 4] 64 with
  | .unsupported msg => msg.contains "parameter-range" && msg.contains "unpacked"
  | _ => false

end Examples.«system-verilog».sem2.parameter_range_fifo
