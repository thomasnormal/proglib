import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.constant_reduction_e
open LeanModels.Sv
open LeanModels.Sv.Kernel
load_design_sv2 constantReduction
  from "Examples/system-verilog/sem2/constant_reduction_e/constant_reduction_e.sv.json"
def outputs : Res (List String) := do
  let d ← constantReduction.e
  let rows ← runCoreMemRows d d.initial [[]]
  .ok (rows.map (fun s => SvState.showSignal (CoreMemState.view d s) "y"))
#guard match constantReduction.e with
  | .ok d => d.scalar.decls.toList.any (fun x => x.name == "y" && x.width == 1)
  | _ => false
#guard outputs == .ok ["1"]
end Examples.«system-verilog».sem2.constant_reduction_e
