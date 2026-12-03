import LeanModels.Sv.Load

namespace Examples.systemVerilog.eventAggregateSingularRefuse.proof

open LeanModels.Sv
open LeanModels.Sv.SelfCheck

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/event_aggregate_singular_refuse/event_aggregate_singular_refuse.sv.json"
  let .ok design := loadEnvelopeDesign text
    | throw (IO.userError "aggregate event fixture failed to load")
  unless match elabTimedDesign 4096 design with
    | .error message => message.contains "indexed aggregate event controls"
    | .ok _ => false do
    throw (IO.userError "aggregate event fixture was not refused")

#eval fixtureReceipt

end Examples.systemVerilog.eventAggregateSingularRefuse.proof
