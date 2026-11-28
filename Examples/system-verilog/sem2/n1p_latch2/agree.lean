/- Canonical-E receipt for the memory-route always_latch wrong-answer fix.
   IEEE 1800-2023 §9.2.2.3 defines always_latch as a level-sensitive
   procedural process. -/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.MemCycle

namespace Examples.«system-verilog».sem2.n1p_latch2.agree

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 n1p_latch2 from "Examples/system-verilog/sem2/n1p_latch2/n1p_latch2.sv.json"

def outputs : Res (List String) := do
  let d ← instantiateMem2 n1p_latch2.pdesign [] 2000
  let rows ← runMem2 d 2000 [
    [("en", LVec.ofNat 1 1), ("d", LVec.ofNat 8 0xA5)],
    [("en", LVec.ofNat 1 0), ("d", LVec.ofNat 8 0x3C)],
    [("en", LVec.ofNat 1 1), ("d", LVec.ofNat 8 0xFF)],
    [("en", LVec.ofNat 1 0), ("d", LVec.ofNat 8 0x00)]]
  .ok (rows.map fun s => SvState.showSignal s "o")

#guard outputs == .ok ["10100101", "10100101", "11111111", "11111111"]

end Examples.«system-verilog».sem2.n1p_latch2.agree
