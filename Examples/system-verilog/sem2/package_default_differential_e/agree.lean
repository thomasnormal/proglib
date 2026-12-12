import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.package_default_differential_e
open LeanModels.Sv
open LeanModels.Sv.Kernel
set_option maxRecDepth 100000 in
load_design_sv2 packageDefaultDifferential
  from "Examples/system-verilog/sem2/package_default_differential_e/package_default_differential_e.sv.json"

def stimuli : List SvState :=
  [[("a", LVec.ofNat 3 0), ("b", LVec.ofNat 5 0)],
   [("a", LVec.ofNat 3 5), ("b", LVec.ofNat 5 17)],
   [("a", LVec.lit "xxx"), ("b", LVec.lit "xxxxx")],
   [("a", LVec.lit "zzz"), ("b", LVec.lit "zzzzz")]]

def outputs : Res (List (String × String)) := do
  let d ← packageDefaultDifferential.e
  let rows ← runCoreMemRows d d.initial stimuli
  .ok (rows.map fun s =>
    (SvState.showSignal (CoreMemState.view d s) "ya",
     SvState.showSignal (CoreMemState.view d s) "yb"))

#guard match packageDefaultDifferential.e with
  | .ok d => d.memories.size == 0 && d.processes.size == 6
  | _ => false
#guard outputs == .ok [("000", "00000"), ("101", "10001"), ("xxx", "xxxxx"), ("zzz", "zzzzz")]
end Examples.«system-verilog».sem2.package_default_differential_e
