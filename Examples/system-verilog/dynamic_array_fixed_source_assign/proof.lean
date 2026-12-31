import LeanModels.Sv.SelfCheck

namespace Examples.systemVerilog.dynamicArrayFixedSourceAssign.proof

open LeanModels.Sv

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/dynamic_array_fixed_source_assign/dynamic_array_fixed_source_assign.sv.json"
  let .ok design := SelfCheck.loadEnvelopeDesign text
    | throw (IO.userError "dynamic fixed-source assignment fixture failed to load")
  unless SelfCheck.runSelfCheck design 4096 == .ok ["PASS"] do
    throw (IO.userError "dynamic fixed-source assignment fixture disagrees")

#eval fixtureReceipt

end Examples.systemVerilog.dynamicArrayFixedSourceAssign.proof
