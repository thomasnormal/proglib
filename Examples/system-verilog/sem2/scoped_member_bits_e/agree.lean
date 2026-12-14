import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.scoped_member_bits_e

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 scopedMemberBits from
  "Examples/system-verilog/sem2/scoped_member_bits_e/scoped_member_bits_e.sv.json"

def stimulus : List SvState :=
  [[("a", LVec.ofNat 8 0)],
   [("a", LVec.ofNat 8 0xa5)],
   [("a", LVec.lit "xxxxxxxx")],
   [("a", LVec.lit "zzzzzzzz")]]

def outputs : Res (List String) := do
  let d ← scopedMemberBits.e
  let rows ← runCoreMemRows d d.initial stimulus
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view d s) "b")

#guard outputs == .ok ["00000000", "10100101", "xxxxxxxx", "zzzzzzzz"]

end Examples.«system-verilog».sem2.scoped_member_bits_e
