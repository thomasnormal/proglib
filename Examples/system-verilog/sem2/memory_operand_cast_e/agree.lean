import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.memory_operand_cast_e

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 memoryOperandCast
  from "Examples/system-verilog/sem2/memory_operand_cast_e/memory_operand_cast_e.sv.json"

def rows : Res (List (List String)) := do
  let d ← PDesign.instantiateCoreMem memoryOperandCast.pdesign [8, 4]
  let initial ← d.initialState
  let ss ← runCoreMemRows d initial [
    [("i", LVec.ofNat 2 0)], [("i", LVec.ofNat 2 1)],
    [("i", LVec.ofNat 2 2)], [("i", LVec.ofNat 2 3)],
    [("i", LVec.xVec 2)], [("i", LVec.lit "1z")]]
  .ok (ss.map fun s => [
    SvState.showSignal (CoreMemState.view d s) "u8",
    SvState.showSignal (CoreMemState.view d s) "u4",
    SvState.showSignal (CoreMemState.view d s) "u16",
    SvState.showSignal (CoreMemState.view d s) "s8",
    SvState.showSignal (CoreMemState.view d s) "s16"])

#guard rows == .ok [
  ["00010010", "0010", "0000000000010010", "11111110", "1111111111111110"],
  ["11110000", "0000", "0000000011110000", "11111000", "1111111111111000"],
  ["xxxx0101", "0101", "00000000xxxx0101", "01111111", "0000000001111111"],
  ["zzzz0011", "0011", "00000000zzzz0011", "10000000", "1111111110000000"],
  ["xxxxxxxx", "xxxx", "00000000xxxxxxxx", "xxxxxxxx", "xxxxxxxxxxxxxxxx"],
  ["xxxxxxxx", "xxxx", "00000000xxxxxxxx", "xxxxxxxx", "xxxxxxxxxxxxxxxx"]]

end Examples.«system-verilog».sem2.memory_operand_cast_e
