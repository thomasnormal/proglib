import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.issue12_r17_param_cast

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 castS1 from
  "Examples/system-verilog/sem2/issue12_r17_param_cast/cast_s1.sv.json"
load_design_sv2 castS5 from
  "Examples/system-verilog/sem2/issue12_r17_param_cast/cast_s5.sv.json"
load_design_sv2 castS7 from
  "Examples/system-verilog/sem2/issue12_r17_param_cast/cast_s7.sv.json"
load_design_sv2 castS64 from
  "Examples/system-verilog/sem2/issue12_r17_param_cast/cast_s64.sv.json"
load_design_sv2 castU1 from
  "Examples/system-verilog/sem2/issue12_r17_param_cast/cast_u1.sv.json"
load_design_sv2 castU5 from
  "Examples/system-verilog/sem2/issue12_r17_param_cast/cast_u5.sv.json"
load_design_sv2 castU7 from
  "Examples/system-verilog/sem2/issue12_r17_param_cast/cast_u7.sv.json"
load_design_sv2 castU64 from
  "Examples/system-verilog/sem2/issue12_r17_param_cast/cast_u64.sv.json"

def stimulus : List SvState :=
  [[("x", LVec.lit "00000000")],
   [("x", LVec.lit "10100101")],
   [("x", LVec.lit "00111100")],
   [("x", LVec.lit "xxxxxxxx")],
   [("x", LVec.lit "zzzzzzzz")],
   [("x", LVec.lit "10x1z0x1")]]

def outputs (p : PDesign) (n : Int) : Res (List String) := do
  let d ← PDesign.instantiateE2 p [n]
  let states ← runCoreMemRows d d.initial stimulus
  .ok (states.map fun s => SvState.showSignal (CoreMemState.view d s) "y")

#guard match outputs castU1.pdesign 1 with
  | .ok ["0", "1", "0", "x", "z", "1"] => true
  | _ => false
#guard match outputs castU5.pdesign 5 with
  | .ok ["00000", "00101", "11100", "xxxxx", "zzzzz", "1z0x1"] => true
  | _ => false
#guard match outputs castU7.pdesign 7 with
  | .ok ["0000000", "0100101", "0111100", "xxxxxxx", "zzzzzzz", "0x1z0x1"] => true
  | _ => false
#guard match outputs castU64.pdesign 64 with
  | .ok ["0000000000000000000000000000000000000000000000000000000000000000",
      "0000000000000000000000000000000000000000000000000000000010100101",
      "0000000000000000000000000000000000000000000000000000000000111100",
      "00000000000000000000000000000000000000000000000000000000xxxxxxxx",
      "00000000000000000000000000000000000000000000000000000000zzzzzzzz",
      "0000000000000000000000000000000000000000000000000000000010x1z0x1"] => true
  | _ => false

#guard match outputs castS1.pdesign 1 with
  | .ok ["0", "1", "0", "x", "z", "1"] => true
  | _ => false
#guard match outputs castS5.pdesign 5 with
  | .ok ["00000", "00101", "11100", "xxxxx", "zzzzz", "1z0x1"] => true
  | _ => false
#guard match outputs castS7.pdesign 7 with
  | .ok ["0000000", "0100101", "0111100", "xxxxxxx", "zzzzzzz", "0x1z0x1"] => true
  | _ => false
#guard match outputs castS64.pdesign 64 with
  | .ok ["0000000000000000000000000000000000000000000000000000000000000000",
      "1111111111111111111111111111111111111111111111111111111110100101",
      "0000000000000000000000000000000000000000000000000000000000111100",
      "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx",
      "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz",
      "1111111111111111111111111111111111111111111111111111111110x1z0x1"] => true
  | _ => false

end Examples.«system-verilog».sem2.issue12_r17_param_cast
