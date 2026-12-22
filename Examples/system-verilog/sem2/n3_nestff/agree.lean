import LeanModels.Sv.Ingest2
import LeanModels.Sv.MemCycle
namespace Examples.«system-verilog».sem2.n3_nestff.agree
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 n3_nestff from "Examples/system-verilog/sem2/n3_nestff/n3_nestff.sv.json"
def outputs : Res (List String) := do
  let d ← instantiateMem2 n3_nestff.pdesign []
  let rows ← runMem2 d 2000 [[("clk", LVec.ofNat 1 0), ("d", LVec.ofNat 4 10)], [("clk", LVec.ofNat 1 1), ("d", LVec.ofNat 4 3)], [("clk", LVec.ofNat 1 0), ("d", LVec.lit "x1z0")], [("clk", LVec.ofNat 1 1), ("d", LVec.ofNat 4 6)]]
  .ok (rows.map fun s => SvState.showSignal s "o")
/- IEEE 1800-2023 §6.8 and Table 6-7 leave an undriven 4-state variable at x.
   Xcelium 26.09-s001 agrees with these rows. Icarus 13.0 reports z for the
   untouched variable bits because it treats this continuous-assignment target
   as a net. -/
#guard outputs == .ok [
  "xxxxxxxxxxxxxxxx",
  "1100xxxx11000011",
  "1100xxxx11000011",
  "1001xxxx10010110"]

end Examples.«system-verilog».sem2.n3_nestff.agree
