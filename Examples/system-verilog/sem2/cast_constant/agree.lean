import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.RunEArray

namespace Examples.«system-verilog».sem2.cast_constant

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 castConstant from
  "Examples/system-verilog/sem2/cast_constant/cast_constant.sv.json"

def stimulus : List SvState :=
  [[("i", LVec.ofNat 8 0x00)],
   [("i", LVec.ofNat 8 0x01)],
   [("i", LVec.ofNat 8 0xff)],
   [("i", LVec.lit "xxxxxxxx")],
   [("i", LVec.lit "zzzzzzzz")],
   [("i", LVec.lit "10x1z0x1")]]

def outputs : Res (List String) := do
  let rows ← runE0Array (Elab.ofDesign2 castConstant.sem) σ_src 64 stimulus
  .ok (rows.map fun r =>
    SvState.showSignal (Elab.view (Elab.ofDesign2 castConstant.sem) r.2.store) "o")

#guard match outputs with
  | .ok ["00001000", "00001001", "00000111", "xxxxxxxx", "xxxxxxxx", "xxxxxxxx"] => true
  | _ => false

end Examples.«system-verilog».sem2.cast_constant
