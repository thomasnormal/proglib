/- Constant generate steps use the source-shaped evaluator from IEEE 1800-2023 §27.4.
   The six scalar outputs exercise additive, subtractive, multiplicative, signed
   parameter and unsigned parameter steps. -/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.HierarchyCoreMem
namespace Examples.«system-verilog».sem2.generate_step_constant_e
open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 generateStepConstant
  from "Examples/system-verilog/sem2/generate_step_constant_e/generate_step_constant_e.sv.json"

#guard match PDesign.instantiateE2 generateStepConstant.pdesign [4, 3] with
  | .ok _ => true
  | .timeout | .unsupported _ => false

def outputs : IO Unit := do
  let d ← match PDesign.instantiateE2 generateStepConstant.pdesign [4, 3] with
    | .ok d => pure d
    | .timeout => throw (IO.userError "instantiate timeout")
    | .unsupported e => throw (IO.userError e)
  match runCoreMemRows d d.initial [[]] with
  | .ok states => states.forM (fun s =>
      let v := CoreMemState.view d s
      IO.println (String.intercalate " " [
        SvState.showSignal v "add4_hit", SvState.showSignal v "sub3_hit",
        SvState.showSignal v "mul2_hit", SvState.showSignal v "param_hit",
        SvState.showSignal v "signed_hit", SvState.showSignal v "unsigned_hit"]))
  | .timeout => throw (IO.userError "run timeout")
  | .unsupported e => throw (IO.userError e)
#eval outputs
end Examples.«system-verilog».sem2.generate_step_constant_e
