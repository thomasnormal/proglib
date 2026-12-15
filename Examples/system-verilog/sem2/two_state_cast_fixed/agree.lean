import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.RunEArray

namespace Examples.«system-verilog».sem2.two_state_cast_fixed

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 twoStateCastFixed from
  "Examples/system-verilog/sem2/two_state_cast_fixed/two_state_cast_fixed.sv.json"

def stimulus : List SvState :=
  [[("a", LVec.ofNat 8 0x01)],
   [("a", LVec.ofNat 8 0xff)],
   [("a", LVec.lit "xxxxxxxx")],
   [("a", LVec.lit "zzzzzzzz")]]

def outputs : Res (List String) := do
  let rows ← runE0Array (Elab.ofDesign2 twoStateCastFixed.sem) σ_src 64 stimulus
  .ok (rows.map fun r => SvState.showSignal (Elab.view (Elab.ofDesign2 twoStateCastFixed.sem) r.2.store) "y")

#guard match outputs with
  | .ok ["00000001", "11111111", "00000000", "00000000"] => true
  | _ => false

end Examples.«system-verilog».sem2.two_state_cast_fixed
