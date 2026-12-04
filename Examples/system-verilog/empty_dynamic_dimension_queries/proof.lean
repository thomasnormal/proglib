import LeanModels.Sv.SelfCheck

namespace Examples.systemVerilog.emptyDynamicDimensionQueries.proof

open LeanModels.Sv

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/empty_dynamic_dimension_queries/empty_dynamic_dimension_queries.sv.json"
  let .ok design := SelfCheck.loadEnvelopeDesign text
    | throw (IO.userError "empty dynamic dimension fixture failed to load")
  unless SelfCheck.runSelfCheck design 4096 ==
      .ok ["Q=0 -1 0 -1 0 -1"] do
    throw (IO.userError "empty dynamic dimension fixture disagrees")

#eval fixtureReceipt

end Examples.systemVerilog.emptyDynamicDimensionQueries.proof
