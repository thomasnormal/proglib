import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.nonliteral_initializer_refuse
open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 nonliteralInitializerRefuse
  from "Examples/system-verilog/sem2/nonliteral_initializer_refuse/nonliteral_initializer_refuse.sv.json"

#guard nonliteralInitializerRefuse.pdesign.decls.any (fun d => d.init.isSome)
#guard match PDesign.instantiateCoreMem nonliteralInitializerRefuse.pdesign [] with
  | .unsupported msg => msg.contains "Initializer:signal-dependent"
  | _ => false

end Examples.«system-verilog».sem2.nonliteral_initializer_refuse
