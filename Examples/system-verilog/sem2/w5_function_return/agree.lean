import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.w5_function_return

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 w5 from
  "Examples/system-verilog/sem2/w5_function_return/w5_function_return.sv.json"

def rows : Res (List String) := do
  let d ← PDesign.instantiateCoreMem w5.pdesign []
  let states ← runCoreMemRows d d.initial
    [[("a", LVec.ofNat 8 0xb5)], [("a", LVec.ofNat 8 0x65)],
     [("a", LVec.xVec 8)], [("a", LVec.lit "zzzzzzzz")]]
  .ok (states.map fun s => SvState.showSignal (CoreMemState.view d s) "y")

#guard rows == .ok [
  "11111111111111111111111110110101",
  "00000000000000000000000001100101",
  "00000000000000000000000000000000",
  "00000000000000000000000000000000"]

end Examples.«system-verilog».sem2.w5_function_return
