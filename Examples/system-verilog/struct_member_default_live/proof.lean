import LeanModels.Sv.SelfCheck

namespace Examples.systemVerilog.structMemberDefaultLive.proof

open LeanModels.Sv

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/struct_member_default_live/struct_member_default_live.sv.json"
  let .ok design := SelfCheck.loadEnvelopeDesign text
    | throw (IO.userError "struct member default fixture failed to load")
  unless SelfCheck.runSelfCheck design 4096 == .ok ["A=5 B=x"] do
    throw (IO.userError "struct member default fixture disagrees")

#eval fixtureReceipt

end Examples.systemVerilog.structMemberDefaultLive.proof
