import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
import LeanModels.Sv.MemCycle
namespace Examples.«system-verilog».sem2.memory_signed_cast_gate
open LeanModels.Sv
open LeanModels.Sv.Kernel
load_design_sv2 signedMemoryCast from
  "Examples/system-verilog/sem2/memory_signed_cast_gate/memory_signed_cast_gate.sv.json"
def rows : Res (List String) := do
  let d ← signedMemoryCast.e
  let ss ← runCoreMemRows d d.initial [
    [("clk", LVec.ofNat 1 0), ("d", LVec.ofInt 8 (-1))],
    [("clk", LVec.ofNat 1 1), ("d", LVec.ofInt 8 (-1))],
    [("clk", LVec.ofNat 1 0), ("d", LVec.ofInt 8 (-2))],
    [("clk", LVec.ofNat 1 1), ("d", LVec.ofInt 8 (-2))]]
  .ok (ss.map fun s => SvState.showSignal (CoreMemState.view d s) "q")
#guard match signedMemoryCast.e with
  | .ok d => d.processes.size == 2
  | _ => false
#guard rows == .ok ["xxxxxxxxxxxxxxxx", "1111111111111111", "1111111111111111", "1111111111111110"]

private def memDesign : MemDesign2 := signedMemoryCast.pdesign.instantiateMemD2 []
def memCycleRows : Res (List String) := do
  let ss ← runMem2 memDesign 128 [
    [("clk", LVec.ofNat 1 0), ("d", LVec.ofInt 8 (-1))],
    [("clk", LVec.ofNat 1 1), ("d", LVec.ofInt 8 (-1))],
    [("clk", LVec.ofNat 1 0), ("d", LVec.ofInt 8 (-2))],
    [("clk", LVec.ofNat 1 1), ("d", LVec.ofInt 8 (-2))]]
  .ok (ss.map fun s => SvState.showSignal s "q")
#guard memCycleRows == .ok ["00000000xxxxxxxx", "0000000011111111",
  "0000000011111111", "0000000011111110"]
end Examples.«system-verilog».sem2.memory_signed_cast_gate
