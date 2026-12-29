import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.member_nested_e
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 memberNested from "Examples/system-verilog/sem2/member_nested_e/member_nested_e.sv.json"
def outputs : Res (List String) := do
  let d ← PDesign.instantiateE2 memberNested.pdesign [] (PDesign.surfaceFuel [])
  let rs ← runCoreMemRows d d.initial [
    [("i", LVec.ofNat 1 0)],
    [("i", LVec.ofNat 1 1)]]
  .ok (rs.map fun s => SvState.showSignal (CoreMemState.view d s) "result")
#guard outputs == .ok ["xxxx", "xxxx"]
end Examples.«system-verilog».sem2.member_nested_e
