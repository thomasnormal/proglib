import LeanModels.Sv.SelfCheck

namespace Examples.systemVerilog.fopenBinaryModeRefuse.proof

open LeanModels.Sv

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/fopen_binary_mode_refuse/fopen_binary_mode_refuse.sv.json"
  let .ok design := SelfCheck.loadEnvelopeDesign text
    | throw (IO.userError "binary fopen fixture failed to load")
  unless match SelfCheck.runSelfCheck design 4096 with
    | .unsupported _ => true
    | _ => false do
    throw (IO.userError "binary fopen fixture was not refused")

#eval fixtureReceipt

end Examples.systemVerilog.fopenBinaryModeRefuse.proof
