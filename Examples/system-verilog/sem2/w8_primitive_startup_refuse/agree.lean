/-
  W8 primitive-startup containment.  The primitive output moves from x to a
  driven value during time-zero settling after an initial blocking write, so
  the derived edge process needs the startup Active event queue.  Canonical E
  refuses this source-shaped family until that queue is modeled.
  IEEE 1800-2023 §§4.4 and 4.5.
-/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.w8_primitive_startup_refuse.agree
open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 p20s from "Examples/system-verilog/sem2/w8_primitive_startup_refuse/p20_src.sv.json"
load_design_sv2 p20r from "Examples/system-verilog/sem2/w8_primitive_startup_refuse/p20_rev.sv.json"

#guard match p20s.e with
  | .unsupported msg => msg.startsWith "Event:primitive-startup-edge"
  | _ => false
#guard match p20r.e with
  | .unsupported msg => msg.startsWith "Event:primitive-startup-edge"
  | _ => false

end Examples.«system-verilog».sem2.w8_primitive_startup_refuse.agree
