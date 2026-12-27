/- Generated instance output-port drivers are flattened through the ordinary hierarchy route.
   IEEE 1800-2023 §§23.3.3 and 27.4. -/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.HierarchyCoreMem
namespace Examples.«system-verilog».sem2.generated_instance_output_vector_e.agree
open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 generatedInstanceOutputVector
  from "Examples/system-verilog/sem2/generated_instance_output_vector_e/generated_instance_output_vector_e.sv.json"

#guard match PDesign.instantiateE2H generatedInstanceOutputVector.pdesign generatedInstanceOutputVector.plib [] with
  | .ok _ => true
  | .timeout | .unsupported _ => false

def outputs : IO Unit := do
  let d ← match PDesign.instantiateE2H generatedInstanceOutputVector.pdesign generatedInstanceOutputVector.plib [] with
    | .ok d => pure d
    | .timeout => throw (IO.userError "instantiate timeout")
    | .unsupported e => throw (IO.userError e)
  let rows := [[("a", LVec.lit "0000")], [("a", LVec.lit "1010")], [("a", LVec.lit "1111")]]
  match runCoreMemRows d d.initial rows with
  | .ok states => states.forM (fun s => IO.println (SvState.showSignal (CoreMemState.view d s) "y"))
  | .timeout => throw (IO.userError "run timeout")
  | .unsupported e => throw (IO.userError e)
#eval outputs
end Examples.«system-verilog».sem2.generated_instance_output_vector_e.agree

open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 bodylessGeneratedInstance
  from "Examples/system-verilog/sem2/generated_instance_output_vector_e/bodyless_generated_instance_e.sv.json"

#guard match PDesign.instantiateE2H bodylessGeneratedInstance.pdesign bodylessGeneratedInstance.plib [] with
  | .unsupported e => e == "module 'bodyless_leaf' has no body"
  | .ok _ | .timeout => false
