import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.for_parameter_affine_e
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 loop from "Examples/system-verilog/sem2/for_parameter_affine_e/for_parameter_affine_e.sv.json"
#guard match PDesign.instantiateE2 loop.pdesign [4] with | .ok _ => true | _ => false
#guard match PDesign.instantiateE2 loop.pdesign [0] with | .ok _ => true | _ => false
#guard match PDesign.instantiateE2 loop.pdesign [1] with | .ok _ => true | _ => false

def rows : Res (List String) := do
  let d ← PDesign.instantiateE2 loop.pdesign [4]
  let initial ← d.initialState
  let stimulus : List SvState :=
    [[("a", LVec.ofNat 8 0)], [ ("a", LVec.ofNat 8 1)],
     [("a", LVec.ofNat 8 4)], [("a", LVec.ofNat 8 0xa5)]]
  let out ← runCoreMemRows d initial stimulus
  .ok (out.map fun s => SvState.showSignal (CoreMemState.view d s) "y")

#guard rows matches .ok ["0", "1", "1", "1"]
end Examples.«system-verilog».sem2.for_parameter_affine_e
