import LeanModels.Sv.Load

namespace Examples.systemVerilog.assignDynamicResolution.proof

open LeanModels.Sv
open LeanModels.Sv.SelfCheck

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/assign_dynamic_resolution/assign_dynamic_resolution.sv.json"
  let .ok design := loadEnvelopeDesign text
    | throw (IO.userError "dynamic-driver fixture failed to load")
  unless match elabTimedDesign 4096 design with
    | .error message => message.contains "multiple continuous drivers"
    | .ok _ => false do
    throw (IO.userError "dynamic-driver fixture was not refused")

#eval fixtureReceipt

end Examples.systemVerilog.assignDynamicResolution.proof
