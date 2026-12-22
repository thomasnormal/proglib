import LeanModels.Sv.Ingest2
import LeanModels.Sv.MemCycle
namespace Examples.«system-verilog».sem2.n3_nest3b.agree
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 n3_nest3b from "Examples/system-verilog/sem2/n3_nest3b/n3_nest3b.sv.json"
def outputs : Res (List String) := do
  let d ← instantiateMem2 n3_nest3b.pdesign []
  let rows ← runMem2 d 2000 [[("d", LVec.ofNat 4 10)], [("d", LVec.ofNat 4 3)], [("d", LVec.lit "x1z0")]]
  .ok (rows.map fun s => SvState.showSignal s "o")
/- IEEE 1800-2023 §6.8 and Table 6-7 leave an undriven 4-state variable at x.
   Xcelium 26.09-s001 agrees with these rows. Icarus 13.0 reports z for the
   untouched variable bits because it treats this continuous-assignment target
   as a net. -/
#guard outputs == .ok [
  "1010101111000101010101011010xxxxxxxx",
  "1010101111000110011001110011xxxxxxxx",
  "1010101111001z0x1z0x1z01x1z0xxxxxxxx"]

end Examples.«system-verilog».sem2.n3_nest3b.agree
