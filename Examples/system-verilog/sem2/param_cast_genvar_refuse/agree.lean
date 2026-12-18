import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.param_cast_genvar_refuse

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 paramCastGenvarRefuse from
  "Examples/system-verilog/sem2/param_cast_genvar_refuse/param_cast_genvar_refuse.sv.json"

def width (d : Nat) : Nat :=
  if d ≤ 1 then 1 else if d ≤ 3 then 2 else 3

def one (d idx : Nat) : Res String := do
  let design ← paramCastGenvarRefuse.e d
  let width := width d
  let states ← runCoreMemRows design design.initial
    [[("i_idx", LVec.ofNat width idx)]]
  let state := states.getD 0 design.initial
  pure (SvState.showSignal (CoreMemState.view design state) "o_match")

def outputs : Res (List String) := do
  let a ← one 1 0
  let b ← one 1 1
  let c ← one 2 0
  let d ← one 2 1
  let e ← one 2 2
  let f ← one 2 3
  let g ← one 4 0
  let h ← one 4 1
  let i ← one 4 2
  let j ← one 4 3
  let k ← one 5 0
  let l ← one 5 4
  let m ← one 5 7
  pure [a, b, c, d, e, f, g, h, i, j, k, l, m]

#guard outputs == .ok ["1", "0", "01", "10", "00", "00", "0001", "0010",
  "0100", "1000", "00001", "10000", "00000"]

end Examples.«system-verilog».sem2.param_cast_genvar_refuse
