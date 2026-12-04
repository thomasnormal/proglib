import LeanModels.Sv.SelfCheck

namespace Examples.systemVerilog.assertoffImmediateRefuse.proof

open LeanModels.Sv

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/assertoff_immediate_refuse/assertoff_immediate_refuse.sv.json"
  let .ok design := SelfCheck.loadEnvelopeDesign text
    | throw (IO.userError "assertion-control fixture failed to load")
  unless match SelfCheck.runSelfCheck design 4096 with
    | .unsupported message => message.contains "AssertionControl:with-immediate-assertion"
    | _ => false do
    throw (IO.userError "assertion-control fixture was not refused")

#eval fixtureReceipt

end Examples.systemVerilog.assertoffImmediateRefuse.proof
