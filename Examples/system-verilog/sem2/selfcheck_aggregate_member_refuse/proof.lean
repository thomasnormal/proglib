import LeanModels.Sv.SelfCheck
namespace Examples.«system-verilog».sem2.selfcheck_aggregate_member_refuse
open LeanModels.Sv
open LeanModels.Sv.SelfCheck

def receipt : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/sem2/selfcheck_aggregate_member_refuse/selfcheck_aggregate_member_refuse.sv.json"
  let .ok design := loadEnvelopeDesign text
    | throw (IO.userError "aggregate-member fixture failed to load")
  let result := runSelfCheck design 4096
  unless match result with
      | .unsupported msg => msg.contains "unknown aggregate member"
      | _ => false do
    throw (IO.userError "expected loud aggregate-member refusal")

#eval receipt
end Examples.«system-verilog».sem2.selfcheck_aggregate_member_refuse
