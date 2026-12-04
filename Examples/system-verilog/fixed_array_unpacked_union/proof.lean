import LeanModels.Sv.SelfCheck

namespace Examples.systemVerilog.fixedArrayUnpackedUnion.proof

open LeanModels.Sv

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile "Examples/system-verilog/fixed_array_unpacked_union/fixed_array_unpacked_union.sv.json"
  let .ok design := SelfCheck.loadEnvelopeDesign text
    | throw (IO.userError "fixed-array-unpacked-union fixture failed to load")
  unless match SelfCheck.runSelfCheck design 4096 with
      | .unsupported msg => msg.contains "unknown aggregate member"
      | _ => false do
    throw (IO.userError "expected loud aggregate-member refusal")

#eval fixtureReceipt

end Examples.systemVerilog.fixedArrayUnpackedUnion.proof
