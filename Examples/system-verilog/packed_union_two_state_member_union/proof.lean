import LeanModels.Sv.SelfCheck

namespace Examples.systemVerilog.packedUnionTwoStateMemberUnion.proof

open LeanModels.Sv

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/packed_union_two_state_member_union/packed_union_two_state_member_union.sv.json"
  let .ok design := SelfCheck.loadEnvelopeDesign text
    | throw (IO.userError "packed-union-two-state-member-union fixture failed to load")
  unless SelfCheck.runSelfCheck design 8192 == .ok ["PASS"] do
    throw (IO.userError "packed-union-two-state-member-union fixture disagrees")

#eval fixtureReceipt

end Examples.systemVerilog.packedUnionTwoStateMemberUnion.proof
