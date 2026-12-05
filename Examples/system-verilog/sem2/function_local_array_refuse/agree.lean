import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.function_local_array_refuse
open LeanModels.Sv LeanModels.Sv.Kernel
#guard_msgs (drop error) in
load_design_sv2 functionLocalArray
  from "Examples/system-verilog/sem2/function_local_array_refuse/function_local_array_refuse.sv.json"

def stimulus : List SvState :=
  [[("x", LVec.ofNat 8 0x00)],
   [("x", LVec.ofNat 8 0x03)],
   [("x", LVec.ofNat 8 0x08)],
   [("x", LVec.lit "xxxxxxxx")],
   [("x", LVec.lit "zzzzzzzz")]]

def outputs : Res (List String) := do
  let d ← PDesign.instantiateCoreMem functionLocalArray.pdesign []
  let rows ← runCoreMemRows d d.initial stimulus
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view d s) "y")

def refusal : String := "AssignmentExpression:function-local-target"

#guard match outputs with
  | .unsupported msg => msg == refusal
  | _ => false
end Examples.«system-verilog».sem2.function_local_array_refuse
