import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.automatic_function_call_clocked_e
open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 automaticFunctionCallClocked
  from "Examples/system-verilog/sem2/automatic_function_call_clocked_e/automatic_function_call_clocked_e.sv.json"

def rows (w : Int) : Res (List String) := do
  let d ← PDesign.instantiateCoreMem automaticFunctionCallClocked.pdesign [w]
  let states ← runCoreMemRows d d.initial
    [[("clk", LVec.ofNat 1 0), ("d", LVec.ofNat 32 0x01234567)],
     [("clk", LVec.ofNat 1 1), ("d", LVec.ofNat 32 0x01234567)],
     [("clk", LVec.ofNat 1 0), ("d", LVec.lit "x1234567")],
     [("clk", LVec.ofNat 1 1), ("d", LVec.lit "x1234567")]]
  .ok (states.map fun s => SvState.showSignal (CoreMemState.view d s) "q")

#guard rows 32 == .ok [
  "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx",
  "11100110101000101100010010000000",
  "11100110101000101100010010000000",
  "00000000000000000000000000000000"]
def narrowRefusal : String := "Resize:target-narrower-than-expression"

#guard match rows 8 with
  | .unsupported msg => msg == narrowRefusal
  | _ => false

end Examples.«system-verilog».sem2.automatic_function_call_clocked_e
