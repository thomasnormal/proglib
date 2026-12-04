import LeanModels.Sv.Load

namespace Examples.systemVerilog.postponedOutputOrder.proof

open LeanModels.Sv
open LeanModels.Sv.SelfCheck

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/postponed_output_order/postponed_output_order.sv.json"
  let .ok design := loadEnvelopeDesign text
    | throw (IO.userError "postponed output fixture failed to load")
  unless match elabTimedDesign 4096 design with
    | .error message => message.contains "competing postponed output"
    | .ok _ => false do
    throw (IO.userError "postponed output fixture was not refused")

#eval fixtureReceipt

end Examples.systemVerilog.postponedOutputOrder.proof
