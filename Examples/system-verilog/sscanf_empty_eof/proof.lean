import LeanModels.Sv.SelfCheck

namespace Examples.systemVerilog.sscanfEmptyEof.proof

open LeanModels.Sv

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/sscanf_empty_eof/sscanf_empty_eof.sv.json"
  let .ok design := SelfCheck.loadEnvelopeDesign text
    | throw (IO.userError "sscanf empty EOF fixture failed to load")
  unless SelfCheck.runSelfCheck design 4096 ==
      .ok ["sscanf-empty-eof result=-1 destination=123"] do
    throw (IO.userError "sscanf empty EOF fixture disagrees")

#eval fixtureReceipt

end Examples.systemVerilog.sscanfEmptyEof.proof
