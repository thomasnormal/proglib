import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.parameter_dependent_sized_constant_e

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 parameterDependentSizedConstant from
  "Examples/system-verilog/sem2/parameter_dependent_sized_constant_e/parameter_dependent_sized_constant_e.sv.json"

def outputs (d : Int) : Res (List String) := do
  let design ← PDesign.instantiateCoreMem parameterDependentSizedConstant.pdesign [d]
  let stimulus := match d with
    | 1 => [[("i_data", LVec.ofNat 1 1)]]
    | 2 => [[("i_data", LVec.ofNat 2 2)]]
    | 4 => [[("i_data", LVec.ofNat 4 10)]]
    | _ => []
  let rows ← runCoreMemRows design design.initial stimulus
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view design s) "o_data")

#guard outputs 1 == .ok ["0"]
#guard outputs 2 == .ok ["10"]
#guard outputs 4 == .ok ["1010"]

end Examples.«system-verilog».sem2.parameter_dependent_sized_constant_e
