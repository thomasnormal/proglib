import LeanModels.Sv.Load
namespace Examples.systemVerilog.alwaysCombStartOrder.proof
open LeanModels.Sv LeanModels.Sv.SelfCheck
set_option autoImplicit false
def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile "Examples/system-verilog/always_comb_start_order/always_comb_start_order.sv.json"
  let .ok design := loadEnvelopeDesign text | throw (IO.userError "always_comb startup fixture failed to load")
  unless match elabTimedDesign 4096 design with
    | .error message => message.contains "time-zero initial/always_comb"
    | .ok _ => false do
    throw (IO.userError "always_comb startup fixture was not refused")
#eval fixtureReceipt
end Examples.systemVerilog.alwaysCombStartOrder.proof
