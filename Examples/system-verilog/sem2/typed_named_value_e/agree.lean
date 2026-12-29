import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.typed_named_value_e
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 typedNamedValue from "Examples/system-verilog/sem2/typed_named_value_e/typed_named_value_e.sv.json"
def outputs : Res (List String) := do
  let d ← PDesign.instantiateE2 typedNamedValue.pdesign [] (PDesign.surfaceFuel [])
  let rs ← runCoreMemRows d d.initial [
    [("i", LVec.ofNat 1 0)],
    [("i", LVec.ofNat 1 1)]]
  .ok (rs.map fun s => SvState.showSignal (CoreMemState.view d s) "result")
#guard outputs == .ok ["xxxx", "xxxx"]
end Examples.«system-verilog».sem2.typed_named_value_e
