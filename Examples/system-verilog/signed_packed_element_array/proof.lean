import LeanModels.Sv.SelfCheck

namespace Examples.systemVerilog.signedPackedElementArray.proof

open LeanModels.Sv

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/signed_packed_element_array/signed_packed_element_array.sv.json"
  let .ok design := SelfCheck.loadEnvelopeDesign text
    | throw (IO.userError "signed packed element fixture failed to load")
  unless SelfCheck.runSelfCheck design 4096 == .ok ["RESULT=001100"] do
    throw (IO.userError "signed packed element fixture disagrees")

#eval fixtureReceipt

end Examples.systemVerilog.signedPackedElementArray.proof
