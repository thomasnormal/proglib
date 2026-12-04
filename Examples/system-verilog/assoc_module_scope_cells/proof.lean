import LeanModels.Sv.SelfCheck

namespace Examples.systemVerilog.assocModuleScopeCells.proof

open LeanModels.Sv

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/assoc_module_scope_cells/assoc_module_scope_cells.sv.json"
  let .ok design := SelfCheck.loadEnvelopeDesign text
    | throw (IO.userError "associative module-scope fixture failed to load")
  unless SelfCheck.runSelfCheck design 4096 ==
      .ok ["EMPTY=0", "DEFAULT=0", "COUNT=2 V=42", "PASS"] do
    throw (IO.userError "associative module-scope fixture disagrees")

#eval fixtureReceipt

end Examples.systemVerilog.assocModuleScopeCells.proof
