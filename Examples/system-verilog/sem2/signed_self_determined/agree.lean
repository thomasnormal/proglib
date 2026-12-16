import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.signed_self_determined

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 signedSelfDetermined
  from "Examples/system-verilog/sem2/signed_self_determined/signed_self_determined.sv.json"

def output (row : List (String × LVec)) : Res (String × String) := do
  let design ← signedSelfDetermined.e 8
  let rows ← runCoreMemRows design design.initial [row]
  let state := rows.getD 0 design.initial
  pure (SvState.showSignal (CoreMemState.view design state) "signed_lt",
    SvState.showSignal (CoreMemState.view design state) "unsigned_ge")

#guard output [("a", LVec.ofNat 8 0x80), ("b", LVec.ofNat 8 1), ("u", LVec.ofNat 8 0x80)] == .ok ("1", "1")
#guard output [("a", LVec.ofNat 8 0x7f), ("b", LVec.ofNat 8 0x80), ("u", LVec.ofNat 8 0x7f)] == .ok ("0", "0")
#guard output [("a", LVec.ofNat 8 0xff), ("b", LVec.ofNat 8 0), ("u", LVec.ofNat 8 0xff)] == .ok ("1", "1")
#guard output [("a", LVec.ofNat 8 1), ("b", LVec.ofNat 8 0xff), ("u", LVec.ofNat 8 1)] == .ok ("0", "0")
#guard output [("a", LVec.lit "x0000000"), ("b", LVec.ofNat 8 1), ("u", LVec.ofNat 8 0x80)] == .ok ("x", "1")
#guard output [("a", LVec.ofNat 8 1), ("b", LVec.lit "z0000000"), ("u", LVec.lit "z0000000")] == .ok ("x", "x")
#guard output [("a", LVec.lit "xxxxxxxx"), ("b", LVec.lit "zzzzzzzz"), ("u", LVec.lit "xxxxxxxx")] == .ok ("x", "x")

end Examples.«system-verilog».sem2.signed_self_determined
