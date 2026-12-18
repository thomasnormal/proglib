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

def outputAt (w : Nat) (row : List (String × LVec)) : Res (String × String) := do
  let design ← signedSelfDetermined.e w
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

-- The parameter point changes both signed operands and the unsigned operand.
-- The fixed 8'h80 literal is converted in the comparison context at each
-- elaborated width (§11.8.1).
#guard outputAt 4 [("a", LVec.ofNat 4 8), ("b", LVec.ofNat 4 1), ("u", LVec.ofNat 4 8)] == .ok ("1", "0")
#guard outputAt 4 [("a", LVec.ofNat 4 7), ("b", LVec.ofNat 4 8), ("u", LVec.ofNat 4 7)] == .ok ("0", "0")
#guard outputAt 4 [("a", LVec.lit "xxxx"), ("b", LVec.ofNat 4 1), ("u", LVec.ofNat 4 8)] == .ok ("x", "0")
#guard outputAt 4 [("a", LVec.lit "zzzz"), ("b", LVec.ofNat 4 1), ("u", LVec.lit "zzzz")] == .ok ("x", "x")
#guard outputAt 5 [("a", LVec.ofNat 5 16), ("b", LVec.ofNat 5 1), ("u", LVec.ofNat 5 16)] == .ok ("1", "0")
#guard outputAt 5 [("a", LVec.ofNat 5 15), ("b", LVec.ofNat 5 16), ("u", LVec.ofNat 5 15)] == .ok ("0", "0")
#guard outputAt 5 [("a", LVec.lit "xxxxx"), ("b", LVec.ofNat 5 1), ("u", LVec.ofNat 5 16)] == .ok ("x", "0")
#guard outputAt 5 [("a", LVec.lit "zzzzz"), ("b", LVec.ofNat 5 1), ("u", LVec.lit "zzzzz")] == .ok ("x", "x")
#guard outputAt 9 [("a", LVec.ofNat 9 256), ("b", LVec.ofNat 9 1), ("u", LVec.ofNat 9 256)] == .ok ("1", "1")
#guard outputAt 9 [("a", LVec.ofNat 9 255), ("b", LVec.ofNat 9 256), ("u", LVec.ofNat 9 255)] == .ok ("0", "1")
#guard outputAt 9 [("a", LVec.lit "xxxxxxxxx"), ("b", LVec.ofNat 9 1), ("u", LVec.ofNat 9 256)] == .ok ("x", "1")
#guard outputAt 9 [("a", LVec.lit "zzzzzzzzz"), ("b", LVec.ofNat 9 1), ("u", LVec.lit "zzzzzzzzz")] == .ok ("x", "x")

end Examples.«system-verilog».sem2.signed_self_determined
