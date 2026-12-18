import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.param_cast_memory_bit_refuse
open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 paramCastMemoryBitRefuse
  from "Examples/system-verilog/sem2/param_cast_memory_bit_refuse/param_cast_memory_bit_refuse.sv.json"

def output (p : Nat) (bits : String) : Res String := do
  let d ← paramCastMemoryBitRefuse.e p
  let states ← runCoreMemRows d d.initial [[("i", LVec.lit bits)]]
  match states with
  | [s] => pure (SvState.showSignal (CoreMemState.view d s) "y")
  | _ => .unsupported "unexpected row count"

#guard output 1 "00" == .ok "1"
#guard output 1 "01" == .ok "0"
#guard output 1 "10" == .ok "0"
#guard output 1 "11" == .ok "0"
#guard output 1 "xx" == .ok "x"
#guard output 1 "zz" == .ok "x"
#guard output 2 "00" == .ok "1"
#guard output 2 "01" == .ok "0"
#guard output 2 "10" == .ok "0"
#guard output 2 "11" == .ok "0"
#guard output 2 "xx" == .ok "x"
#guard output 2 "zz" == .ok "x"
#guard output 4 "00" == .ok "1"
#guard output 4 "01" == .ok "0"
#guard output 4 "10" == .ok "0"
#guard output 4 "11" == .ok "0"
#guard output 4 "xx" == .ok "x"
#guard output 4 "zz" == .ok "x"
#guard output 5 "00" == .ok "1"
#guard output 5 "01" == .ok "0"
#guard output 5 "10" == .ok "0"
#guard output 5 "11" == .ok "0"
#guard output 5 "xx" == .ok "x"
#guard output 5 "zz" == .ok "x"
#guard output 8 "00" == .ok "1"
#guard output 8 "01" == .ok "0"
#guard output 8 "10" == .ok "0"
#guard output 8 "11" == .ok "0"
#guard output 8 "xx" == .ok "x"
#guard output 8 "zz" == .ok "x"

end Examples.«system-verilog».sem2.param_cast_memory_bit_refuse
