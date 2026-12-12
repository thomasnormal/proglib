import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
open LeanModels.Sv
open LeanModels.Sv.Kernel
load_design_sv2 packageParentChildDefault
  from "Examples/system-verilog/sem2/package_parent_child_default_e/package_parent_child_default_e.sv.json"
def stimulus : List SvState :=
  [[("a", LVec.ofNat 4 0), ("b", LVec.ofNat 6 0)],
   [("a", LVec.ofNat 4 9), ("b", LVec.ofNat 6 45)],
   [("a", LVec.lit "xxxx"), ("b", LVec.lit "xxxxxx")],
   [("a", LVec.lit "zzzz"), ("b", LVec.lit "zzzzzz")]]
def main : IO Unit := do
  match packageParentChildDefault.e with
  | .ok d => match runCoreMemRows d d.initial stimulus with
    | .ok rows => rows.forM fun s =>
        let ya := SvState.showSignal (CoreMemState.view d s) "ya"
        let yb := SvState.showSignal (CoreMemState.view d s) "yb"
        IO.println s!"ROW {ya} {yb}"
    | .timeout => throw (IO.userError "E timed out")
    | .unsupported msg => throw (IO.userError msg)
  | .timeout => throw (IO.userError "E elaboration timed out")
  | .unsupported msg => throw (IO.userError msg)
