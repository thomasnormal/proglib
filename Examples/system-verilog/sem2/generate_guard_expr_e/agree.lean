import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.generate_guard_expr_e

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 generateGuardExpr from
  "Examples/system-verilog/sem2/generate_guard_expr_e/generate_guard_expr_e.sv.json"

def rows (width : Int) : Res (List String) := do
  let d ← PDesign.instantiateE2 generateGuardExpr.pdesign [width]
    (PDesign.surfaceFuel [width])
  let rs ← runCoreMemRows d d.initial [
    [("a", LVec.ofLogic .l0)], [("a", LVec.ofLogic .l1)],
    [("a", LVec.ofLogic .lx)], [("a", LVec.ofLogic .lz)] ]
  .ok (rs.map fun s => SvState.showSignal (CoreMemState.view d s) "y")

#guard rows 2 == .ok ["0", "1", "x", "z"]
#guard rows 1 == .ok ["0", "0", "0", "0"]

end Examples.«system-verilog».sem2.generate_guard_expr_e
