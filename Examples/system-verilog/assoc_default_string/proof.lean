import LeanModels.Sv.SelfCheck

namespace Examples.systemVerilog.assocDefaultString.proof

open LeanModels.Sv

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/assoc_default_string/assoc_default_string.sv.json"
  let .ok design := SelfCheck.loadEnvelopeDesign text
    | throw (IO.userError "associative default fixture failed to load")
  unless SelfCheck.runSelfCheck design 4096 ==
      .ok ["SEEDED=3 NUM=1 EXISTS=1", "SEEDED_DELETE=-2 NUM=0",
           "DEFAULT=5 NUM=0", "WRITTEN=9 NUM=1", "DELETE=5 NUM=0",
           "EXISTS=0", "CONVERT=-2"] do
    throw (IO.userError "associative default fixture disagrees")

#eval fixtureReceipt

end Examples.systemVerilog.assocDefaultString.proof
