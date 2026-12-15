import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.two_state_cast_widen.oracle

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 twoStateCastWiden from
  "Examples/system-verilog/sem2/two_state_cast_widen/two_state_cast_widen.sv.json"

def stimulus : List SvState :=
  [[("a", LVec.ofNat 4 0x0)],
   [("a", LVec.ofNat 4 0x1)],
   [("a", LVec.ofNat 4 0xf)],
   [("a", LVec.lit "xxxx")],
   [("a", LVec.lit "zzzz")]]

def outputs : Res (List String) := do
  let states ← run2 twoStateCastWiden.sem σ_src 64 stimulus
  .ok (states.map fun s => SvState.showSignal s "y")

end Examples.«system-verilog».sem2.two_state_cast_widen.oracle

open Examples.«system-verilog».sem2.two_state_cast_widen.oracle

def main : IO Unit := do
  match outputs with
  | .ok rows => for (row, i) in rows.zipIdx do IO.println ("ROW " ++ toString i ++ " y=" ++ row)
  | .timeout => throw (IO.userError "ordinary E timed out")
  | .unsupported msg => throw (IO.userError msg)
