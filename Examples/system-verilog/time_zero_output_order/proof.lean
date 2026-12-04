import LeanModels.Sv.Load

namespace Examples.systemVerilog.timeZeroOutputOrder.proof

open LeanModels.Sv
open LeanModels.Sv.SelfCheck

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/time_zero_output_order/time_zero_output_order.sv.json"
  let .ok design := loadEnvelopeDesign text
    | throw (IO.userError "time-zero output-order fixture failed to load")
  unless design.initialOrderReport.isSome do
    throw (IO.userError "time-zero output-order fixture was not refused")
  unless startupOrderReport design |>.isSome do
    throw (IO.userError "timed output-order fixture was not refused")
  unless (runSelfCheck design 4096).toOption == none do
    throw (IO.userError "time-zero output-order fixture unexpectedly ran")

#eval fixtureReceipt

end Examples.systemVerilog.timeZeroOutputOrder.proof
