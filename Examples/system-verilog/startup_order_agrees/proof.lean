import LeanModels.Sv.Load

namespace Examples.systemVerilog.startupOrderAgrees.proof

open LeanModels.Sv
open LeanModels.Sv.SelfCheck

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/startup_order_agrees/startup_order_agrees.sv.json"
  let .ok design := loadEnvelopeDesign text
    | throw (IO.userError "startup agreeing fixture failed to load")
  let .ok world := elabTimedDesign 4096 design
    | throw (IO.userError "startup agreeing fixture failed to elaborate")
  unless startupOrderReport design |>.isSome do
    throw (IO.userError "startup agreeing fixture did not retain the startup obligation")
  unless world.out.flush == [] do
    throw (IO.userError "startup agreeing fixture emitted before driving")

#eval fixtureReceipt

end Examples.systemVerilog.startupOrderAgrees.proof
