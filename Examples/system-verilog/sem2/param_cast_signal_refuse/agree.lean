import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.param_cast_signal_refuse
open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 paramCastSignalRefuse
  from "Examples/system-verilog/sem2/param_cast_signal_refuse/param_cast_signal_refuse.sv.json"

def output (p : Nat) (bits : String) : Res String := do
  let d ← paramCastSignalRefuse.e p
  let states ← runCoreMemRows d d.initial [[("x", LVec.lit bits)]]
  match states with
  | [s] => pure (SvState.showSignal (CoreMemState.view d s) "y")
  | _ => .unsupported "unexpected row count"

#guard output 1 "00000000" == .ok "0"
#guard output 1 "00000001" == .ok "0"
#guard output 1 "xxxx0101" == .ok "0"
#guard output 2 "xxxx0101" == .ok "0"
#guard output 4 "xxxx0101" == .ok "1"
#guard output 5 "xxxx0101" == .ok "x"
#guard output 8 "xxxx0101" == .ok "x"
#guard output 4 "xxxx1010" == .ok "0"
#guard output 5 "xxxx1010" == .ok "0"
#guard output 8 "xxxx1010" == .ok "0"
#guard output 4 "zzzz0101" == .ok "1"
#guard output 5 "zzzz0101" == .ok "x"
#guard output 8 "zzzz0101" == .ok "x"

end Examples.«system-verilog».sem2.param_cast_signal_refuse
