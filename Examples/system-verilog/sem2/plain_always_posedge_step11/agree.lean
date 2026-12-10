import LeanModels.Sv.Ingest2

/-!
The regenerated Slang envelope retains a plain `always @(posedge clk)` as
the parser's `AlwaysEvent` node. The semantic cycle tier has no event-list
constructor yet, so it preserves that node as a loud
`ProceduralBlockSymbol:Always` refusal. The source-shaped node is pinned
separately so this guard cannot pass by dropping the event control.
-/

namespace Examples.«system-verilog».sem2.plain_always_posedge_step11.agree

open LeanModels.Sv

load_design_sv2 plainAlwaysPosedgeStep11
  from "Examples/system-verilog/sem2/plain_always_posedge_step11/plain_always_posedge_step11.sv.json"

load_design_sv2 plainAlwaysKindsStep11
  from "Examples/system-verilog/sem2/plain_always_posedge_step11/plain_always_kinds_step11.sv.json"

#guard plainAlwaysPosedgeStep11.pdesign.others == []
#guard match plainAlwaysPosedgeStep11.pdesign.processes with
  | [.alwaysEvent [{ signal := "clk", edge := .posedge }] _] => true
  | _ => false
#guard match plainAlwaysPosedgeStep11.sem.processes.toList with
  | [.unsupported "ProceduralBlockSymbol:Always" msg] =>
      msg.startsWith "source-level event-controlled always is retained"
  | _ => false
#guard plainAlwaysPosedgeStep11.sem.hasUnsupported

#guard match plainAlwaysKindsStep11.pdesign.processes with
  | [.alwaysEvent [{ signal := "clk", edge := .posedge }] _,
     .alwaysFF "clk" _] => true
  | _ => false
#guard match plainAlwaysKindsStep11.sem.processes.toList with
  | [.unsupported "ProceduralBlockSymbol:Always" _, .alwaysFF "clk" _] => true
  | _ => false

end Examples.«system-verilog».sem2.plain_always_posedge_step11.agree
