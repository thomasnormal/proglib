import LeanModels.Sv.Load

namespace Examples.systemVerilog.finishPendingProcess.proof

open LeanModels.Sv
open LeanModels.Sv.SelfCheck

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/finish_pending_process/finish_pending_process.sv.json"
  let .ok design := loadEnvelopeDesign text
    | throw (IO.userError "finish/pending-process fixture failed to load")
  unless match elabTimedDesign 4096 design with
    | .error message => message.contains "$finish with pending processes"
    | .ok _ => false do
    throw (IO.userError "finish/pending-process fixture was not refused")

#eval fixtureReceipt

end Examples.systemVerilog.finishPendingProcess.proof
