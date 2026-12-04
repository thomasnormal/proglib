import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.generated_array_nested_e
open LeanModels.Sv
open LeanModels.Sv.Kernel

set_option maxRecDepth 100000 in
load_design_sv2 generatedArrayNested from
  "Examples/system-verilog/sem2/generated_array_nested_e/generated_array_nested_e.sv.json"

def stimuli : List SvState :=
  [[("x", LVec.ofNat 8 0), ("taps", LVec.ofNat 8 0)],
   [("x", LVec.ofNat 8 0xa5), ("taps", LVec.ofNat 8 0)],
   [("x", LVec.ofNat 8 0x81), ("taps", LVec.ofNat 8 0x3c)],
   [("x", LVec.lit "xxxxxxxx"), ("taps", LVec.ofNat 8 0xa5)],
   [("x", LVec.ofNat 8 0x55), ("taps", LVec.lit "zzzzzzzz")]]

def outputs : Res (List String) := do
  let d ← PDesign.instantiateCoreMem generatedArrayNested.pdesign [8]
  let rows ← runCoreMemRows d d.initial stimuli
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view d s) "y")

#guard match outputs with
  | .ok ["00000000", "10100101", "10111001", "xxxxxxxx", "xxxxxxx1"] => true
  | _ => false

end Examples.«system-verilog».sem2.generated_array_nested_e
