import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.issue12_r18_param_cast

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 castValue from
  "Examples/system-verilog/sem2/issue12_r18_param_cast/cast_value.sv.json"

def outputs (n : Int) : Res (List String) := do
  let d ← PDesign.instantiateE2 castValue.pdesign [n]
  let rows ← runCoreMemRows d d.initial [[]]
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view d s) "y")

#guard outputs 5 == .ok ["101"]
#guard outputs 7 == .ok ["111"]

end Examples.«system-verilog».sem2.issue12_r18_param_cast
