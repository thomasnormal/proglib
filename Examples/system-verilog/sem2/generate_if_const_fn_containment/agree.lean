import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.generate_if_const_fn_containment

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 containment from
  "Examples/system-verilog/sem2/generate_if_const_fn_containment/generate_if_const_fn_containment.sv.json"

#guard match (containment.sem 0).processes.toList with
  | [Process2.assign (.ident "y") (.binary .xor (.ident "a") (.lit bits))] =>
      bits.bits == #[.l1, .l0, .l1, .l0, .l0, .l1, .l0, .l1]
  | _ => false
#guard match containment.e 0 with
  | .ok _ => true
  | _ => false
#guard match PDesign.instantiateCoreMem containment.pdesign [0] with
  | .ok _ => true
  | _ => false

end Examples.«system-verilog».sem2.generate_if_const_fn_containment
