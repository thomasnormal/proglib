import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.explicit_conversion_constant_e
open LeanModels.Sv
open LeanModels.Sv.Kernel
load_design_sv2 explicitConversion
  from "Examples/system-verilog/sem2/explicit_conversion_constant_e/explicit_conversion_constant_e.sv.json"
def stimulus : List SvState :=
  [[("a", LVec.ofNat 8 0)], [("a", LVec.ofNat 8 1)],
   [("a", LVec.lit "xxxxxxxx")], [("a", LVec.lit "zzzzzzzz")]]
def outputs : Res (List String) := do
  let d ← explicitConversion.e
  let rows ← runCoreMemRows d d.initial stimulus
  .ok (rows.map (fun s => SvState.showSignal (CoreMemState.view d s) "y"))
#guard outputs == .ok ["00001000", "00001001", "xxxxxxxx", "xxxxxxxx"]
end Examples.«system-verilog».sem2.explicit_conversion_constant_e
