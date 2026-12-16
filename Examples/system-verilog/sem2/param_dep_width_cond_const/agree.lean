import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.param_dep_width_cond_const

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 paramDepWidthCondConst
  from "Examples/system-verilog/sem2/param_dep_width_cond_const/param_dep_width_cond_const.sv.json"

def one (d : Nat) (bits : String) : Res String := do
  let design ← paramDepWidthCondConst.e d
  let rows ← runCoreMemRows design design.initial [[("i_data", LVec.lit bits)]]
  let state := rows.getD 0 design.initial
  pure (SvState.showSignal (CoreMemState.view design state) "o_data")

def outputs : Res (List String) := do
  let a ← one 1 "x"
  let b ← one 2 "10"
  let c ← one 3 "101"
  let d ← one 4 "x011"
  let e ← one 8 "z0101010"
  let f ← one 16 "0001001000110100"
  pure [a, b, c, d, e, f]

#guard outputs == .ok ["0", "10", "101", "x011", "z0101010", "0001001000110100"]

end Examples.«system-verilog».sem2.param_dep_width_cond_const
