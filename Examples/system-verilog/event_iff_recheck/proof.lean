import LeanModels.Sv.SelfCheck

namespace Examples.systemVerilog.eventIffRecheck.proof

open LeanModels.Sv

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/event_iff_recheck/event_iff_recheck.sv.json"
  let .ok design := SelfCheck.loadEnvelopeDesign text
    | throw (IO.userError "event iff fixture failed to load")
  unless match SelfCheck.runSelfCheck design 4096 with
    | .unsupported msg => msg.contains "SignalEventControl:iff"
    | _ => false do
    throw (IO.userError "event iff fixture disagrees")

#eval fixtureReceipt

end Examples.systemVerilog.eventIffRecheck.proof
