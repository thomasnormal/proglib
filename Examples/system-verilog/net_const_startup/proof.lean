import LeanModels.Sv.Load

namespace Examples.systemVerilog.netConstStartup.proof

open LeanModels.Sv
open LeanModels.Sv.SelfCheck

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/net_const_startup/net_const_startup.sv.json"
  let .ok design := loadEnvelopeDesign text
    | throw (IO.userError "net startup fixture failed to load")
  unless match elabTimedDesign 4096 design with
    | .error message => message.contains "continuous-net startup reads"
    | .ok _ => false do
    throw (IO.userError "net startup fixture was not refused")

#eval fixtureReceipt

end Examples.systemVerilog.netConstStartup.proof
