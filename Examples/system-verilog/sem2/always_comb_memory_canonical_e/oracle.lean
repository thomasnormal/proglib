import Examples.«system-verilog».sem2.always_comb_memory_canonical_e.agree
open LeanModels.Sv
open Examples.«system-verilog».sem2.always_comb_memory_canonical_e

def main : IO Unit := do
  match outputs with
  | .unsupported msg => IO.println s!"E REFUSAL {msg}"
  | .ok _ => throw (IO.userError "E unexpectedly ran")
  | .timeout => throw (IO.userError "E timed out")
