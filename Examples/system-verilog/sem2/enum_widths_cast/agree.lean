import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.enum_widths_cast

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 enumWidthsCast
  from "Examples/system-verilog/sem2/enum_widths_cast/enum_widths_cast.sv.json"

#guard enumWidthsCast.e matches .ok _

def one (bits : String) : Res (List String) := do
  let design ← enumWidthsCast.e
  let rows ← runCoreMemRows design design.initial [[("i_a", LVec.lit bits)]]
  let state := rows.getD 0 design.initial
  pure <| ["o2", "o3", "o4", "o5", "o6", "o7", "o8"].map
    (SvState.showSignal (CoreMemState.view design state))

#guard one "00000000" == .ok ["00000010", "00000100", "00001000", "00010000", "00100000", "01000000", "10000000"]
#guard one "00000101" == .ok ["00000111", "00000001", "00001101", "00010101", "00100101", "01000101", "10000101"]
#guard one "xxxx0101" == .ok ["xxxx0111", "xxxx0001", "xxxx1101", "xxxx0101", "xxxx0101", "xxxx0101", "xxxx0101"]
#guard one "zzzzzzzz" == .ok ["xxxxxxxx", "xxxxxxxx", "xxxxxxxx", "xxxxxxxx", "xxxxxxxx", "xxxxxxxx", "xxxxxxxx"]

end Examples.«system-verilog».sem2.enum_widths_cast
