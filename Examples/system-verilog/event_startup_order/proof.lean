import LeanModels.Sv.Load

namespace Examples.systemVerilog.eventStartupOrder.proof

open LeanModels.Sv
open LeanModels.Sv.SelfCheck

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/event_startup_order/event_startup_order.sv.json"
  let .ok design := loadEnvelopeDesign text
    | throw (IO.userError "event startup fixture failed to load")
  unless match elabTimedDesign 4096 design with
    | .ok _ => true
    | .error _ => false do
    throw (IO.userError "event startup fixture failed to elaborate")

#eval fixtureReceipt

end Examples.systemVerilog.eventStartupOrder.proof
