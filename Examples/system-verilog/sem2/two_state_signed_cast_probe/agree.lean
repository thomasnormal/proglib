import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.RunEArray
namespace Examples.«system-verilog».sem2.two_state_signed_cast_probe
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 probe from "Examples/system-verilog/sem2/two_state_signed_cast_probe/two_state_signed_cast_probe.sv.json"
def stimulus : List SvState :=
  [[("as", LVec.ofNat 8 0), ("au", LVec.ofNat 8 0)],
   [("as", LVec.ofNat 8 255), ("au", LVec.ofNat 8 255)],
   [("as", LVec.lit "xxxxxxxx"), ("au", LVec.lit "xxxxxxxx")],
   [("as", LVec.lit "zzzzzzzz"), ("au", LVec.lit "zzzzzzzz")]]
def outputs : Res (List (String × String)) := do
  let rows ← runE0Array (Elab.ofDesign2 probe.sem) σ_src 64 stimulus
  .ok (rows.map fun r =>
    let v := Elab.view (Elab.ofDesign2 probe.sem) r.2.store
    (SvState.showSignal v "ys", SvState.showSignal v "yu"))
#eval outputs
#guard match outputs with
  | .ok [("00000000", "00000000"), ("11111111", "11111111"), ("00000000", "00000000"), ("00000000", "00000000")] => true
  | _ => false
end Examples.«system-verilog».sem2.two_state_signed_cast_probe
