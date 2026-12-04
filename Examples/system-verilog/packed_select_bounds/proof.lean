import LeanModels.Sv.SelfCheck

namespace Examples.systemVerilog.packedSelectBounds.proof

open LeanModels.Sv

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/packed_select_bounds/packed_select_bounds.sv.json"
  let .ok design := SelfCheck.loadEnvelopeDesign text
    | throw (IO.userError "packed select fixture failed to load")
  unless SelfCheck.runSelfCheck design 4096 == .ok ["ASC=1010 OOB=x"] do
    throw (IO.userError "packed select fixture disagrees")

#eval fixtureReceipt

end Examples.systemVerilog.packedSelectBounds.proof
