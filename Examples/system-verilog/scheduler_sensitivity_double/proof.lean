import LeanModels.Sv.Load

namespace Examples.systemVerilog.schedulerSensitivityDouble.proof

open LeanModels.Sv
open LeanModels.Sv.SelfCheck

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/scheduler_sensitivity_double/scheduler_sensitivity_double.sv.json"
  let .ok design := loadEnvelopeDesign text
    | throw (IO.userError "scheduler sensitivity fixture failed to load")
  unless match elabTimedDesign 4096 design with
    | .error message => message.contains "repeated same-timestep startup writes"
    | .ok _ => false do
    throw (IO.userError "scheduler sensitivity fixture was not refused")

#eval fixtureReceipt

end Examples.systemVerilog.schedulerSensitivityDouble.proof
