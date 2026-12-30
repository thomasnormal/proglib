/-
Examples/system-verilog/sem2/gstep_stride — SUPPORTED (IEEE 1800-2023 §27.4):
the source-shaped stride-2 step `i += 2` is evaluated as a constant step and
expands the even lanes of the four-bit output.

  gstep_stride.sv      — the SystemVerilog source
  gstep_stride.sv.json — generated envelope (extractors/sv/extract.py --top gstep_stride)
  agree.lean — THIS FILE
-/
import LeanModels.Sv.Ingest2

namespace Examples.«system-verilog».sem2.gstep_stride.agree

load_design_sv2 gstep_stride from "Examples/system-verilog/sem2/gstep_stride/gstep_stride.sv.json"
open LeanModels.Sv
open LeanModels.Sv.Kernel

/-! The symbolic loader now admits the source-shaped step and exposes the
parameterized design family. -/

#guard gstep_stride.pdesign.name == "gstep_stride"
#guard (gstep_stride 4).name == "gstep_stride"

def stimuli : List SvState := [
  [("a", LVec.lit "1111")], [("a", LVec.lit "1010")], [("a", LVec.lit "0101")]]

def outputs : Res (List String) := do
  let d ← gstep_stride.e 4
  let rows ← runCoreMemRows d d.initial stimuli
  .ok (rows.map (fun st => SvState.showSignal (CoreMemState.view d st) "y"))

#guard outputs == .ok ["x1x1", "x0x0", "x1x1"]

end Examples.«system-verilog».sem2.gstep_stride.agree
