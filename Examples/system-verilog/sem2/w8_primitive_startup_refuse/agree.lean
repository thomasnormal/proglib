/-
  W8 primitive-startup containment.  The the primitive input is written by a time-zero initial process. This is the
  first canonical-E wall, before the derived-edge startup queue can be checked.
  IEEE 1800-2023 §§4.4-4.7 and 28.
-/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.w8_primitive_startup_refuse.agree
open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 p20s from "Examples/system-verilog/sem2/w8_primitive_startup_refuse/p20_src.sv.json"
load_design_sv2 p20r from "Examples/system-verilog/sem2/w8_primitive_startup_refuse/p20_rev.sv.json"

#guard match p20s.e with
  | .unsupported msg => msg.startsWith "Primitive:initial-input"
  | _ => false
#guard match p20r.e with
  | .unsupported msg => msg.startsWith "Primitive:initial-input"
  | _ => false

end Examples.«system-verilog».sem2.w8_primitive_startup_refuse.agree
