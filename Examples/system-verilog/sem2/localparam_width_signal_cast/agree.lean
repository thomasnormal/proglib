import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.localparam_width_signal_cast

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 localparamWidthSignalCast from
  "Examples/system-verilog/sem2/localparam_width_signal_cast/localparam_width_signal_cast.sv.json"

def one (d : Nat) (en cnt : String) : Res String := do
  let design ← localparamWidthSignalCast.e d
  let width := design.scalarWidth? "i_cnt" |>.getD 1
  let states ← runCoreMemRows design design.initial
    [[("i_en", LVec.ofString? en |>.getD (LVec.xVec 1)),
      ("i_cnt", LVec.ofString? cnt |>.getD (LVec.xVec width))]]
  let state := states.getD 0 design.initial
  pure (SvState.showSignal (CoreMemState.view design state) "o_next")

#guard one 4 "0" "000" == .ok "000"
#guard one 4 "1" "000" == .ok "111"
#guard one 4 "0" "101" == .ok "101"
#guard one 4 "1" "101" == .ok "100"
#guard one 4 "x" "101" == .ok "xxx"
#guard one 4 "z" "101" == .ok "xxx"
#guard one 1 "0" "0" == .ok "0"
#guard one 1 "1" "0" == .ok "1"
#guard one 1 "x" "1" == .ok "x"
#guard one 1 "z" "1" == .ok "x"

end Examples.«system-verilog».sem2.localparam_width_signal_cast
