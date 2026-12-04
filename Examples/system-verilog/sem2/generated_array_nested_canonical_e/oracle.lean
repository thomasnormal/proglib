import Examples.«system-verilog».sem2.generated_array_nested_canonical_e.agree
open LeanModels.Sv LeanModels.Sv.Kernel
open Examples.«system-verilog».sem2.generated_array_nested_canonical_e

def main : IO Unit := do
  IO.println s!"E W=4 REFUSAL {refusal}"
  match outputs8 with
  | .ok rows =>
      for (row, i) in rows.zipIdx do IO.println s!"ROW W=8 i={i} y={row}"
  | .timeout => throw (IO.userError "E W=8 timed out")
  | .unsupported msg => throw (IO.userError s!"E W=8 unsupported: {msg}")
