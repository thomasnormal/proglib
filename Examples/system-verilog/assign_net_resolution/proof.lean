import LeanModels.Sv.Load

namespace Examples.systemVerilog.assignNetResolution.proof

open LeanModels.Sv
open LeanModels.Sv.SelfCheck

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/assign_net_resolution/assign_net_resolution.sv.json"
  let .ok design := loadEnvelopeDesign text
    | throw (IO.userError "multiple-driver fixture failed to load")
  unless match elabTimedDesign 4096 design with
    | .error message => message.contains "multiple continuous drivers"
    | .ok _ => false do
    throw (IO.userError "multiple-driver fixture was not refused")

#eval fixtureReceipt

end Examples.systemVerilog.assignNetResolution.proof
