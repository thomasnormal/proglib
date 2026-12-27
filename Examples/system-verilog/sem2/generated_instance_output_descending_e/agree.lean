/- Generated child outputs retain descending indexed part-select geometry.
   IEEE 1800-2023 §§11.5.1, 23.3.3 and 27.4. -/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.HierarchyCoreMem
namespace Examples.«system-verilog».sem2.generated_instance_output_descending_e.agree
open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 generatedInstanceOutputDescending
  from "Examples/system-verilog/sem2/generated_instance_output_descending_e/generated_instance_output_descending_e.sv.json"

#guard match PDesign.instantiateE2H generatedInstanceOutputDescending.pdesign generatedInstanceOutputDescending.plib [] with
  | .ok _ => true
  | .timeout | .unsupported _ => false

def outputs : IO Unit := do
  let d ← match PDesign.instantiateE2H generatedInstanceOutputDescending.pdesign generatedInstanceOutputDescending.plib [] with
    | .ok d => pure d
    | .timeout => throw (IO.userError "instantiate timeout")
    | .unsupported e => throw (IO.userError e)
  let rows := [[("a", LVec.lit "00000000")], [("a", LVec.lit "10101010")],
    [("a", LVec.lit "11111111")]]
  match runCoreMemRows d d.initial rows with
  | .ok states => states.forM (fun s =>
      let v := CoreMemState.view d s
      IO.println (SvState.showSignal v "y_desc2" ++ " " ++
        SvState.showSignal v "y_desc3" ++ " " ++
        SvState.showSignal v "y_up2" ++ " " ++
        SvState.showSignal v "y_up3" ++ " " ++
        SvState.showSignal v "y_range2" ++ " " ++
        SvState.showSignal v "y_range3"))
  | .timeout => throw (IO.userError "run timeout")
  | .unsupported e => throw (IO.userError e)
#eval outputs
end Examples.«system-verilog».sem2.generated_instance_output_descending_e.agree
