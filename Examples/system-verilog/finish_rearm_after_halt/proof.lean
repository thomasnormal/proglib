import LeanModels.Sv.Load

namespace Examples.systemVerilog.finishRearmAfterHalt.proof

open LeanModels.Sv
open LeanModels.Sv.SelfCheck

set_option autoImplicit false

def driveSteps : Nat → SvM Unit
  | 0 => pure ()
  | n + 1 => do
      let w ← get
      if w.out.halted then pure ()
      else do
        advanceTime 1
        wakeTimers
        slotStep ρ_src 10000
        driveSteps n

def driveFixture : SvM Unit := do
  slotStep ρ_src 10000
  driveSteps 30

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/finish_rearm_after_halt/finish_rearm_after_halt.sv.json"
  let .ok design := loadEnvelopeDesign text
    | throw (IO.userError "finish/rearm fixture failed to load")
  unless match elabTimedDesign 10000 design with
    | .ok world =>
        match SvM.exec driveFixture world with
        | .ok (_, final) => final.out.halted && final.out.flush == ["done 2"]
        | .error _ => false
    | .error _ => false do
    throw (IO.userError "finish/rearm fixture disagrees")

#eval fixtureReceipt

end Examples.systemVerilog.finishRearmAfterHalt.proof
