import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.initial_partselect
open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 initialPartselect
  from "Examples/system-verilog/sem2/initial_partselect/initial_partselect.sv.json"

def outputAt (a : LVec) : Res String := do
  let d ← PDesign.instantiateCoreMem initialPartselect.pdesign []
  let s ← d.initialState
  let s ← d.step s [("a", a)]
  .ok (SvState.showSignal (CoreMemState.view d s) "y")

#guard outputAt (LVec.lit "x") == .ok "xxxx"
#guard outputAt (LVec.lit "3c") == .ok "xxxx"
#guard outputAt (LVec.lit "z5") == .ok "xxxx"

end Examples.«system-verilog».sem2.initial_partselect
