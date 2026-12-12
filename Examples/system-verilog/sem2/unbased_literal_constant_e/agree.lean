import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.unbased_literal_constant_e
open LeanModels.Sv
open LeanModels.Sv.Kernel
load_design_sv2 unbasedLiteral
  from "Examples/system-verilog/sem2/unbased_literal_constant_e/unbased_literal_constant_e.sv.json"
def outputs : Res (List String) := do
  let d ← unbasedLiteral.e
  let rows ← runCoreMemRows d d.initial [[]]
  .ok (rows.map (fun s => SvState.showSignal (CoreMemState.view d s) "y"))
#guard match unbasedLiteral.e with
  | .ok d => d.scalar.decls.toList.any (fun x => x.name == "y" && x.width == 4)
  | _ => false
#guard outputs == .ok ["0000"]
end Examples.«system-verilog».sem2.unbased_literal_constant_e
