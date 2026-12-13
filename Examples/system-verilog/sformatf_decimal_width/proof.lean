import LeanModels.Sv.SelfCheck

namespace Examples.systemVerilog.sformatfDecimalWidth.proof

open LeanModels.Sv

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/sformatf_decimal_width/sformatf_decimal_width.sv.json"
  let .ok design := SelfCheck.loadEnvelopeDesign text
    | throw (IO.userError "sformatf decimal-width fixture failed to load")
  unless SelfCheck.runSelfCheck design 4096 == .ok ["<  7>", "<7>", "<  -7>", "<-7>"] do
    throw (IO.userError "sformatf decimal-width fixture disagrees")

#eval fixtureReceipt

end Examples.systemVerilog.sformatfDecimalWidth.proof
