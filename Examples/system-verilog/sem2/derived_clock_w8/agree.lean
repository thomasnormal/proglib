import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.derived_clock_w8.agree
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 derivedClockW8 from "Examples/system-verilog/sem2/derived_clock_w8/derived_clock_w8.sv.json"

#guard match derivedClockW8.e with
  | .ok d => d.regionOrderGuard
  | _ => false

def stimulus : List SvState := [
  [("clk", LVec.lit "0"), ("d", LVec.lit "1")],
  [("clk", LVec.lit "1"), ("d", LVec.lit "1")],
  [("clk", LVec.lit "0"), ("d", LVec.lit "0")],
  [("clk", LVec.lit "1"), ("d", LVec.lit "0")],
  [("clk", LVec.lit "0"), ("d", LVec.lit "1")],
  [("clk", LVec.lit "1"), ("d", LVec.lit "1")],
  [("clk", LVec.lit "0"), ("d", LVec.lit "1")],
  [("clk", LVec.lit "1"), ("d", LVec.lit "1")],
  [("clk", LVec.lit "0"), ("d", LVec.lit "0")],
  [("clk", LVec.lit "1"), ("d", LVec.lit "0")],
  [("clk", LVec.lit "0"), ("d", LVec.lit "1")],
  [("clk", LVec.lit "1"), ("d", LVec.lit "1")]]

def outputs : Res (List String × List String) := do
  let d ← derivedClockW8.e
  let states ← runCoreMemRows d d.initial stimulus
  .ok (states.map fun s => SvState.showSignal (CoreMemState.view d s) "q",
    states.map fun s => SvState.showSignal (CoreMemState.view d s) "x")

#guard outputs = .ok
  (["x", "x", "x", "x", "x", "0", "0", "0", "0", "1", "1", "1"],
   ["x", "1", "1", "0", "0", "1", "1", "1", "1", "0", "0", "1"])
end Examples.«system-verilog».sem2.derived_clock_w8.agree
