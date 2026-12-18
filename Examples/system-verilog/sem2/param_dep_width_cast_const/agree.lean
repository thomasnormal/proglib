import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.param_dep_width_cast_const

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 paramDepWidthCastConst
  from "Examples/system-verilog/sem2/param_dep_width_cast_const/param_dep_width_cast_const.sv.json"

def output (n : Nat) (v : LVec) : Res String := do
  let d ← paramDepWidthCastConst.e n
  let states ← runCoreMemRows d d.initial [[("i_a", v)]]
  match states with
  | [s] => pure (SvState.showSignal (CoreMemState.view d s) "o_y")
  | _ => .unsupported "unexpected row count"

#guard output 8 (LVec.ofNat 3 0) == .ok "001"
#guard output 8 (LVec.ofNat 3 1) == .ok "010"
#guard output 8 (LVec.ofNat 3 7) == .ok "000"
#guard output 8 (LVec.lit "xxx") == .ok "xxx"
#guard output 8 (LVec.lit "zzz") == .ok "xxx"

end Examples.«system-verilog».sem2.param_dep_width_cast_const
