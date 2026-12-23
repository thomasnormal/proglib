import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.parameter_part_select_e
open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 parameterPartSelectE
  from "Examples/system-verilog/sem2/parameter_part_select_e/parameter_part_select_e.sv.json"

def rows (w : Nat) : Res (List String) := do
  let d ← parameterPartSelectE.e w
  let states := [[("a", LVec.ofNat 8 165)], [ ("a", LVec.xVec 8)],
    [("a", LVec.replicate 8 .lz)]]
  let rs ← runCoreMemRows d d.initial states
  .ok (rs.map fun s => SvState.showSignal (CoreMemState.view d s) "y")

#guard rows 1 == .ok ["1", "x", "z"]
#guard rows 4 == .ok ["0101", "xxxx", "zzzz"]
#guard rows 8 == .ok ["10100101", "xxxxxxxx", "zzzzzzzz"]
#guard parameterPartSelectE.sem 4 |>.decls.toList.any fun d => d.name == "y" && d.width == 4

end Examples.«system-verilog».sem2.parameter_part_select_e
