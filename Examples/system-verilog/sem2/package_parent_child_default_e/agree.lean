import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.package_parent_child_default_e
open LeanModels.Sv
open LeanModels.Sv.Kernel
set_option maxRecDepth 100000 in
load_design_sv2 packageParentChildDefault
  from "Examples/system-verilog/sem2/package_parent_child_default_e/package_parent_child_default_e.sv.json"
def stimulus : List SvState :=
  [[("a", LVec.ofNat 4 0), ("b", LVec.ofNat 6 0)],
   [("a", LVec.ofNat 4 9), ("b", LVec.ofNat 6 45)],
   [("a", LVec.lit "xxxx"), ("b", LVec.lit "xxxxxx")],
   [("a", LVec.lit "zzzz"), ("b", LVec.lit "zzzzzz")]]
def outputs : Res (List (String × String)) := do
  let d ← packageParentChildDefault.e
  let rows ← runCoreMemRows d d.initial stimulus
  .ok (rows.map fun s =>
    (SvState.showSignal (CoreMemState.view d s) "ya",
     SvState.showSignal (CoreMemState.view d s) "yb"))
#guard outputs == .ok [("0000", "000000"), ("1001", "101101"), ("xxxx", "xxxxxx"), ("zzzz", "zzzzzz")]
end Examples.«system-verilog».sem2.package_parent_child_default_e
