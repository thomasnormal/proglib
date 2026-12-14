import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.surface_fuel_0param_e

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 surfaceFuel0Param
  from "Examples/system-verilog/sem2/surface_fuel_0param_e/surface_fuel_0param_e.sv.json"

def outputs : Res (List String) := do
  let d ← PDesign.instantiateCoreMem surfaceFuel0Param.pdesign []
  let s ← d.initialState
  let rows ← runCoreMemRows d s [
    [("i_a", LVec.ofNat 144 0)],
    [("i_a", LVec.ofNat 144 (2^144 - 1))]]
  .ok (rows.map fun st => SvState.showSignal (CoreMemState.view d st) "o_y")

#guard outputs == .ok [String.ofList (List.replicate 144 '0'),
  String.ofList (List.replicate 144 '1')]

end Examples.«system-verilog».sem2.surface_fuel_0param_e
