import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.enum_width5_cast

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 enumWidth5Cast
  from "Examples/system-verilog/sem2/enum_width5_cast/enum_width5_cast.sv.json"

#guard enumWidth5Cast.e matches .ok _

def one (bits : String) : Res String := do
  let design ← enumWidth5Cast.e
  let rows ← runCoreMemRows design design.initial [[("i_a", LVec.lit bits)]]
  let state := rows.getD 0 design.initial
  pure (SvState.showSignal (CoreMemState.view design state) "o_y")

#guard one "00000101" == .ok "00000000000000000000000000000100"
#guard one "xxxx0101" == .ok "000000000000000000000000xxxx0100"
#guard one "zzzz0101" == .ok "000000000000000000000000xxxx0100"

end Examples.«system-verilog».sem2.enum_width5_cast
