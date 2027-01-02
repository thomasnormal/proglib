import LeanModels.Sv.Ingest2
import LeanModels.Sv.RangeGuard2
import LeanModels.Sv.Kernel.CoreMemExec

/-! IEEE 1800-2023 §§6.11, 11.6–11.8 and 27.4. The signed bound
V + 1 fits at each of the first three points. At INT_MAX it becomes
INT_MIN, so the signed and unbounded comparisons select different
iteration lists. An empty loop would leave the output wire undriven. -/

namespace Examples.«system-verilog».sem2.genvar_bound_wrap
open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 onceDesign from
  "Examples/system-verilog/sem2/genvar_bound_wrap/once.sv.json"

private def inputs := ["0", "1", "x", "z"]

private def outputs (mode : Nat) : Res (List String) := do
  let d ← Kernel.PDesign.instantiateCoreMem onceDesign.pdesign [mode] (PDesign.surfaceFuel [mode])
  let rows := inputs.map fun bit => [("a", LVec.lit bit)]
  let states ← runCoreMemRows d d.initial rows
  .ok (states.map fun s => SvState.showSignal (CoreMemState.view d s) "y")

-- INT_MIN, -1, INT_MAX-1. An unconditional refusal fails these controls.
#guard [0, 1, 2].all fun n => outputs n == .ok inputs
#guard [0, 1, 2].all fun n =>
  match (onceDesign.sem n).processes.toList with
  | [.assign (.ident "y") (.ident "a")] => true
  | _ => false

-- At INT_MAX, require the reason at the public entry point.
#guard match (onceDesign.sem 3).firstLoud with
  | some ("Instantiate", msg) => msg == "int32 range: generate 'i' iteration values differ"
  | _ => false

end Examples.«system-verilog».sem2.genvar_bound_wrap
