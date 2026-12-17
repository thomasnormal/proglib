import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.RunEArray

namespace Examples.«system-verilog».sem2.const_fn_pkg_array_signal

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 constFnPkgArray from
  "Examples/system-verilog/sem2/const_fn_pkg_array_signal/const_fn_pkg_array_signal.sv.json"

#guard match constFnPkgArray.e with
  | .ok _ => true
  | _ => false

def stimulus : List SvState :=
  [[("i_a", LVec.ofNat 4 0x0)],
   [("i_a", LVec.ofNat 4 0xf)],
   [("i_a", LVec.lit "xxxx")],
   [("i_a", LVec.lit "zzzz")],
   [("i_a", LVec.lit "10x1")]]

def outputs : Res (List String) := do
  let rows ← runE0Array (Elab.ofDesign2 constFnPkgArray.sem) σ_src 64 stimulus
  .ok (rows.map fun r =>
    SvState.showSignal (Elab.view (Elab.ofDesign2 constFnPkgArray.sem) r.2.store) "o_y")

#guard match outputs with
  | .ok ["0000", "1111", "xxxx", "zzzz", "10x1"] => true
  | _ => false

end Examples.«system-verilog».sem2.const_fn_pkg_array_signal
