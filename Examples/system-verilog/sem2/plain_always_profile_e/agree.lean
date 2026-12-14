import LeanModels.Sv.Ingest2

/-! The source-level event-controlled process remains a parser-shaped node.
The current scalar cycle tier refuses that node explicitly instead of treating
it as `always_ff`. -/
namespace Examples.«system-verilog».sem2.plain_always_profile_e.agree

open LeanModels.Sv

load_design_sv2 plainAlwaysProfileE
  from "Examples/system-verilog/sem2/plain_always_profile_e/plain_always_profile_e.sv.json"

#guard plainAlwaysProfileE.pdesign.others == []
#guard match plainAlwaysProfileE.pdesign.processes with
  | [.alwaysEvent [{ signal := "clk", edge := .posedge }] _] => true
  | _ => false
#guard match plainAlwaysProfileE.sem.processes.toList with
  | [.unsupported "ProceduralBlockSymbol:Always" msg] =>
      msg.startsWith "source-level event-controlled always is retained"
  | _ => false
#guard plainAlwaysProfileE.sem.hasUnsupported

end Examples.«system-verilog».sem2.plain_always_profile_e.agree
