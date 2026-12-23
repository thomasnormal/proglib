import Examples.«system-verilog».sem2.case_always_ff_step11.agree
import Examples.«system-verilog».sem2.plain_always_posedge_step11.agree

open LeanModels.Sv
open Examples.«system-verilog».sem2.plain_always_posedge_step11.agree

def main : IO Unit := do
  match plainAlwaysPosedgeStep11.sem.processes.toList with
  | [.unsupported kind msg] =>
      IO.println s!"REFUSED plain_always_posedge_step11 {kind}: {msg}"
  | _ => throw (IO.userError "plain_always_posedge_step11: expected E refusal")
  match plainAlwaysKindsStep11.sem.processes.toList with
  | [.unsupported kind msg, .alwaysFF clk _] =>
      IO.println s!"REFUSED plain_always_kinds_step11 {kind}: {msg}; retained alwaysFF {clk}"
  | _ => throw (IO.userError "plain_always_kinds_step11: expected E refusal plus alwaysFF")
