import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.size_cast_fn_runtime
open LeanModels.Sv
open LeanModels.Sv.Kernel
load_design_sv2 sizeCastFnRuntime
  from "Examples/system-verilog/sem2/size_cast_fn_runtime/size_cast_fn_runtime.sv.json"

#guard sizeCastFnRuntime.pdesign.crossCheck == []

def runtime : Res (List CoreMemState) := do
  let d ← sizeCastFnRuntime.e
  runCoreMemRows d d.initial
    [[("i_base", LVec.ofNat 16 1), ("i_off", LVec.ofNat 4 2)]]

#guard match sizeCastFnRuntime.e with
  | .ok _ => true
  | _ => false
#guard match runtime with
  | .unsupported msg => msg == "CallExpression:user-function: function '<size cast>' is not declared"
  | _ => false
end Examples.«system-verilog».sem2.size_cast_fn_runtime
