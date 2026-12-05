import LeanModels.Sv.SelfCheck

namespace Examples.systemVerilog.unsizedBasedZeroMsb.proof

open LeanModels.Sv

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/unsized_based_zero_msb/unsized_based_zero_msb.sv.json"
  let .ok design := SelfCheck.loadEnvelopeDesign text
    | throw (IO.userError "unsized based literal fixture failed to load")
  unless SelfCheck.runSelfCheck design 4096 == .ok ["00000000"] do
    throw (IO.userError "unsized based literal fixture disagrees")

#eval fixtureReceipt

end Examples.systemVerilog.unsizedBasedZeroMsb.proof
