import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.function_recursive_refuse
open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 functionRecursive
  from "Examples/system-verilog/sem2/function_recursive_refuse/function_recursive_refuse.sv.json"

def refused : Bool :=
  match do
    let d ← PDesign.instantiateCoreMem functionRecursive.pdesign []
    runCoreMemRows d d.initial [[("a", LVec.ofNat 4 1)]] with
  | .unsupported message => message.contains "recursive"
  | _ => false

#guard refused

end Examples.«system-verilog».sem2.function_recursive_refuse
