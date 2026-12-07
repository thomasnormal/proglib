/-
  Canonical-E receipt for a level-sensitive latch feeding an edge process.

  IEEE 1800-2023 §§9.2.2.3, 9.4.2 and 10.4.2 define the level activation,
  posedge sampling and NBA update. The six-state sequence covers closed/open
  latch updates, held state, and x/z data against Icarus Verilog 13.0 and
  Xcelium 24.03-s004.
-/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.SeqProfile
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.latch_edge_e
open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 latchEdgeE
  from "Examples/system-verilog/sem2/latch_edge_e/latch_edge_e.sv.json"

def stimulus : List SvState :=
  [[("clk", LVec.lit "0"), ("en", LVec.lit "0"), ("d", LVec.lit "0")],
   [("clk", LVec.lit "0"), ("en", LVec.lit "1"), ("d", LVec.lit "0")],
   [("clk", LVec.lit "1"), ("en", LVec.lit "1"), ("d", LVec.lit "0")],
   [("clk", LVec.lit "0"), ("en", LVec.lit "0"), ("d", LVec.lit "1")],
   [("clk", LVec.lit "1"), ("en", LVec.lit "0"), ("d", LVec.lit "1")],
   [("clk", LVec.lit "0"), ("en", LVec.lit "1"), ("d", LVec.lit "x")],
   [("clk", LVec.lit "1"), ("en", LVec.lit "1"), ("d", LVec.lit "x")],
   [("clk", LVec.lit "0"), ("en", LVec.lit "0"), ("d", LVec.lit "z")],
   [("clk", LVec.lit "1"), ("en", LVec.lit "0"), ("d", LVec.lit "z")]]

def outputs : Res (List String) := do
  let d ← latchEdgeE.e
  let states ← runCoreMemRows d d.initial stimulus
  .ok (states.map fun s => SvState.showSignal (CoreMemState.view d s) "q" ++ " " ++
    SvState.showSignal (CoreMemState.view d s) "y")

#guard latchEdgeE.pdesign.others == []
#guard latchEdgeE.sem.processes.size == 2
#guard !latchEdgeE.sem.ffMixedProfileB
#guard outputs == .ok ["x x", "0 x", "0 0", "0 0", "0 0", "x 0", "x x", "x x", "x x"]

end Examples.«system-verilog».sem2.latch_edge_e
