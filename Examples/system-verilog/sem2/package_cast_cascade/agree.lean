import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.package_cast_cascade

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 packageCastCascade
  from "Examples/system-verilog/sem2/package_cast_cascade/package_cast_cascade.sv.json"

#guard packageCastCascade.e matches .ok _

def one (bits : String) : Res String := do
  let design ← packageCastCascade.e
  let rows ← runCoreMemRows design design.initial [[("i_a", LVec.lit bits)]]
  let state := rows.getD 0 design.initial
  pure (SvState.showSignal (CoreMemState.view design state) "o_y")

#guard one "00000" == .ok "00101"
#guard one "00101" == .ok "00000"
#guard one "xxxx1" == .ok "xxxx0"
#guard one "zzzz1" == .ok "xxxx0"

end Examples.«system-verilog».sem2.package_cast_cascade
