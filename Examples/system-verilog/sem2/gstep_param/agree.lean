/-
Examples/system-verilog/sem2/gstep_param — SUPPORTED (IEEE 1800-2023 §27.4): the
source-shaped parameter step `i = i + S` is evaluated at each instantiation point.
At the default point S=1 it expands all four lanes, and the same design remains
parametric for other nonzero constant S values.

  gstep_param.sv      — the SystemVerilog source
  gstep_param.sv.json — generated envelope (extractors/sv/extract.py --top gstep_param)
  agree.lean — THIS FILE
-/
import LeanModels.Sv.Ingest2

namespace Examples.«system-verilog».sem2.gstep_param.agree

load_design_sv2 gstep_param from "Examples/system-verilog/sem2/gstep_param/gstep_param.sv.json"
open LeanModels.Sv
open LeanModels.Sv.Kernel

/-! The symbolic loader now admits the source-shaped step and exposes the
parameterized design family. -/

#guard gstep_param.pdesign.name == "gstep_param"
#guard (gstep_param 4 1).name == "gstep_param"

def stimuli : List SvState := [
  [("a", LVec.lit "1111")], [("a", LVec.lit "1010")], [("a", LVec.lit "0101")]]

def outputs : Res (List String) := do
  let d ← gstep_param.e 4 1
  let rows ← runCoreMemRows d d.initial stimuli
  .ok (rows.map (fun st => SvState.showSignal (CoreMemState.view d st) "y"))

#guard outputs == .ok ["1111", "1010", "0101"]

end Examples.«system-verilog».sem2.gstep_param.agree
