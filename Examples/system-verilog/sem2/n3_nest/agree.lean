import LeanModels.Sv.Ingest2
import LeanModels.Sv.MemCycle
namespace Examples.«system-verilog».sem2.n3_nest.agree
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 n3_nest from "Examples/system-verilog/sem2/n3_nest/n3_nest.sv.json"
def outputs : Res (List String × List String) := do
  let d ← instantiateMem2 n3_nest.pdesign []
  let rows ← runMem2 d 2000 [[("d", LVec.ofNat 4 10)], [("d", LVec.ofNat 4 3)], [("d", LVec.lit "x1z0")]]
  match rows with
  | [a,b,c] => .ok (SvState.showSignal a "o" :: SvState.showSignal b "o" :: SvState.showSignal c "o" :: [], SvState.showSignal a "q" :: SvState.showSignal b "q" :: SvState.showSignal c "q" :: [])
  | _ => .unsupported "rows"
/- IEEE 1800-2023 §6.8 and Table 6-7 leave an undriven 4-state variable at x.
   Xcelium 26.09-s001 agrees with these rows. Icarus 13.0 reports z for the
   untouched variable bits because it treats this continuous-assignment target
   as a net. -/
#guard outputs == .ok (
  (["1010xxxx01011010", "1100xxxx11000011", "z0x1xxxxx0x1x1z0"],
   ["10100110", "00110110", "x1z00110"]))

end Examples.«system-verilog».sem2.n3_nest.agree
