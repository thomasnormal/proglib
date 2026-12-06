import LeanModels.Sv.Load

namespace Examples.systemVerilog.mixedCombEdge.proof

open LeanModels.Sv
open LeanModels.Sv.SelfCheck

set_option autoImplicit false

def fixtureReceipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/mixed_comb_edge/mixed_comb_edge.sv.json"
  let .ok design := loadEnvelopeDesign text
    | throw (IO.userError "mixed combinational/edge fixture failed to load")
  unless match elabTimedDesign 4096 design with
    | .ok _ => true
    | .error _ => false do
    throw (IO.userError "mixed combinational/edge fixture failed to elaborate")

#eval fixtureReceipt

end Examples.systemVerilog.mixedCombEdge.proof
