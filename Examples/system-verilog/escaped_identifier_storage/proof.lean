import LeanModels.Sv.SelfCheck

namespace Examples.systemVerilog.escapedIdentifierStorage.proof

open LeanModels.Sv

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/escaped_identifier_storage/escaped_identifier_storage.sv.json"
  let .ok design := SelfCheck.loadEnvelopeDesign text
    | throw (IO.userError "escaped identifier fixture failed to load")
  unless SelfCheck.runSelfCheck design 4096 == .ok ["A=0a B=05"] do
    throw (IO.userError "escaped identifier fixture disagrees")

#eval fixtureReceipt

end Examples.systemVerilog.escapedIdentifierStorage.proof
