import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.proc_local_automatic_star_e
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 procLocalAutomaticStarE from "Examples/system-verilog/sem2/proc_local_automatic_star_e/proc_local_automatic_star_e.sv.json"
#guard procLocalAutomaticStarE.pdesign.processes.length == 1
#guard match procLocalAutomaticStarE.e with
  | .ok d => match runCoreMemRows d d.initial [[("a", LVec.ofNat 8 0xa5)]] with
      | .ok _ => true
      | _ => false
  | _ => false
end Examples.«system-verilog».sem2.proc_local_automatic_star_e
