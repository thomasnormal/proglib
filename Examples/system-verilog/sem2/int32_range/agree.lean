import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.int32_range

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 int32Range from
  "Examples/system-verilog/sem2/int32_range/int32_range.sv.json"

-- IEEE 1800-2023 §§6.11 and 6.20: the signed 32-bit `int` expression wraps
-- before assignment to the 33-bit output and is sign-extended there.
#guard int32Range.pdesign.int32Agrees []
#guard int32Range.pdesign.crossCheckFull == ([], 2)

def outputs : Res (List String) := do
  let d ← int32Range.e
  let rows ← runCoreMemRows d d.initial [[]]
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view d s) "y")

#guard outputs == .ok ["110000000000000000000000000000000"]

end Examples.«system-verilog».sem2.int32_range
