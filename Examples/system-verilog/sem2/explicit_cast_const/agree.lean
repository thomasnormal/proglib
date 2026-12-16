import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.explicit_cast_const

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 explicitCastConst
  from "Examples/system-verilog/sem2/explicit_cast_const/explicit_cast_const.sv.json"

#guard explicitCastConst.e 0 matches .ok _
#guard explicitCastConst.e 1 matches .ok _
#guard explicitCastConst.e 7 matches .ok _

def one (id : Nat) (bits : String) : Res String := do
  let design ← explicitCastConst.e id
  let rows ← runCoreMemRows design design.initial [[("i_a", LVec.lit bits)]]
  let state := rows.getD 0 design.initial
  pure (SvState.showSignal (CoreMemState.view design state) "o_y")

def outputs : Res (List String) := do
  let a ← one 0 "00000"
  let b ← one 3 "00101"
  let c ← one 7 "10101"
  let d ← one 31 "x0101"
  pure [a, b, c, d]

#guard outputs == .ok ["00000", "00110", "10010", "x1010"]

end Examples.«system-verilog».sem2.explicit_cast_const
