import LeanModels.Sv.Ingest2
import LeanModels.Sv.CombProcTactic
open LeanModels.Sv
open LeanModels.Sv.CombView
namespace Examples.«system-verilog».sem2.nonint_localparam_battery
load_design_sv2 nonintLocalparamBattery from "Examples/system-verilog/sem2/nonint_localparam_battery/nonint_localparam_battery.sv.json"
#guard (nonintLocalparamBattery.sem 4).decls.size > 0
#guard (nonintLocalparamBattery.sem 4).processes.size > 0
#guard_msgs (drop error) in
example : CombDesign (nonintLocalparamBattery.sem 4) := by
  sv_structure
#guard match nonintLocalparamBattery.pdesign.paramEnv2 [4] with
  | .ok e =>
      e.nvals.lookup "MASK" == some (1, 4, false) &&
      e.nvals.lookup "U" == some (2, 4, false) &&
      e.nvals.lookup "BMASK" == some (4, 4, false)
  | _ => false
end Examples.«system-verilog».sem2.nonint_localparam_battery
