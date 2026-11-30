/- Elaboration-time severity checks, IEEE 1800-2023 §20.11. -/
import LeanModels.Sv.Ingest2
namespace Examples.«system-verilog».sem2.elab_task_check_e
open LeanModels.Sv
load_design_sv2 elabCheck from
  "Examples/system-verilog/sem2/elab_task_check_e/elab_task_check_e.sv.json"
#guard elabCheck.pdesign.crossCheckFull.1 == []
#guard match elabCheck.e 4 with | .ok _ => true | _ => false
#guard match elabCheck.e 1 with | .unsupported _ => true | _ => false
#guard match elabCheck.e 3 with | .unsupported _ => true | _ => false
#guard match elabCheck.e 5 with | .ok _ => true | _ => false
#guard match elabCheck.e 6 with | .ok _ => true | _ => false
#guard match elabCheck.e 7 with | .unsupported _ => true | _ => false
#guard match elabCheck.e 8 with | .unsupported _ => true | _ => false
end Examples.«system-verilog».sem2.elab_task_check_e
