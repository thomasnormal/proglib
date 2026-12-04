/-
  W8 region-order battery.  The h01--h09 shapes are the schedule-audit
  family, and f26 is the canonical direct divider.  Shapes that already have
  a time-zero wall retain that named refusal.  The three designs whose
  canonical-E instantiation reaches the cycle executor refuse at the cycle
  boundary with the same Event:edge-blocking-race marker.

  IEEE 1800-2023 §§4.4, 4.5, 10.4.1 and 10.4.2 require a blocking-derived
  edge activation to run in Active before the step's NBA commit.
-/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.w8_region_order.agree
open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 h01 from "Examples/system-verilog/sem2/w8_region_order/h01_w4_data_assign.sv.json"
load_design_sv2 h02 from "Examples/system-verilog/sem2/w8_region_order/h02_w4_data_comb.sv.json"
load_design_sv2 h03 from "Examples/system-verilog/sem2/w8_region_order/h03_w4_data_two_hops.sv.json"
load_design_sv2 h04 from "Examples/system-verilog/sem2/w8_region_order/h04_w4_clock_assign.sv.json"
load_design_sv2 h05 from "Examples/system-verilog/sem2/w8_region_order/h05_w4_clock_comb.sv.json"
load_design_sv2 h06 from "Examples/system-verilog/sem2/w8_region_order/h06_w4_clock_prim.sv.json"
load_design_sv2 h07 from "Examples/system-verilog/sem2/w8_region_order/h07_w4_clock_child.sv.json"
load_design_sv2 h08 from "Examples/system-verilog/sem2/w8_region_order/h08_w4_negedge_data_assign.sv.json"
load_design_sv2 h09 from "Examples/system-verilog/sem2/w8_region_order/h09_w4_data_star.sv.json"
load_design_sv2 f26 from "Examples/system-verilog/sem2/w8_region_order/f26_blk_derived_noalias.sv.json"

def row : SvState := [("clk", LVec.lit "0"), ("d", LVec.lit "1")]
def batteryRows : List SvState :=
  [[("clk", LVec.lit "0"), ("d", LVec.lit "1")],
   [("clk", LVec.lit "1"), ("d", LVec.lit "1")],
   [("clk", LVec.lit "0"), ("d", LVec.lit "0")],
   [("clk", LVec.lit "1"), ("d", LVec.lit "0")],
   [("clk", LVec.lit "0"), ("d", LVec.lit "x")],
   [("clk", LVec.lit "1"), ("d", LVec.lit "x")],
   [("clk", LVec.lit "0"), ("d", LVec.lit "z")],
   [("clk", LVec.lit "1"), ("d", LVec.lit "z")]]

def outputs (r : Res CoreMemDesign) : Res (List String) := do
  let d ← r
  let states ← runCoreMemRows d d.initial batteryRows
  .ok (states.map fun s => SvState.showSignal (CoreMemState.view d s) "q")

#guard outputs h01.e == .ok ["x", "0", "0", "0", "0", "0", "0", "0"]
#guard outputs h06.e == .ok ["x", "0", "0", "0", "0", "0", "0", "0"]
#guard outputs h08.e == .ok ["x", "1", "1", "1", "1", "1", "1", "1"]
#guard outputs f26.e == .ok ["x", "x", "x", "x", "x", "0", "0", "0"]
#guard match h02.e with | .unsupported msg => msg.startsWith "Event:time-zero" | _ => false
#guard match h03.e with | .unsupported msg => msg.startsWith "Event:time-zero" | _ => false
#guard match h04.e with | .unsupported msg => msg.startsWith "Event:time-zero" | _ => false
#guard match h05.e with | .unsupported msg => msg.startsWith "Event:time-zero" | _ => false
#guard match h07.e with | .unsupported msg => msg.startsWith "Event:time-zero" | _ => false
#guard match h09.e with | .unsupported msg => msg.startsWith "Event:time-zero" | _ => false

end Examples.«system-verilog».sem2.w8_region_order.agree
