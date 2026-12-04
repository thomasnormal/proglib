import LeanModels.Sv.SelfCheck

namespace Examples.systemVerilog.typenameTypedef.proof

open LeanModels.Sv

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/typename_typedef/typename_typedef.sv.json"
  let .ok design := SelfCheck.loadEnvelopeDesign text
    | throw (IO.userError "typename typedef fixture failed to load")
  unless SelfCheck.runSelfCheck design 4096 == .ok ["T=<logic[3:0]>"] do
    throw (IO.userError "typename typedef fixture disagrees")

#eval fixtureReceipt

end Examples.systemVerilog.typenameTypedef.proof
