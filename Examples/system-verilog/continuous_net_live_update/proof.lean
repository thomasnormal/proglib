import LeanModels.Sv.Load

namespace Examples.systemVerilog.continuousNetLiveUpdate.proof

open LeanModels.Sv
open LeanModels.Sv.SelfCheck

set_option autoImplicit false

def driveFixture : SvM Unit := do
  slotStep ρ_src 256
  advanceTime 1
  wakeTimers
  slotStep ρ_src 256
  advanceTime 1
  wakeTimers
  slotStep ρ_src 256

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/continuous_net_live_update/continuous_net_live_update.sv.json"
  let .ok design := loadEnvelopeDesign text
    | throw (IO.userError "continuous net fixture failed to load")
  unless match elabTimedDesign 4096 design with
    | .ok world =>
        match SvM.exec driveFixture world with
        | .ok (_, final) => final.out.flush == ["BEFORE=xx", "AFTER=3"]
        | .error _ => false
    | .error _ => false do
    throw (IO.userError "continuous net fixture disagrees")

#eval fixtureReceipt

end Examples.systemVerilog.continuousNetLiveUpdate.proof
