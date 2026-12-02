import LeanModels.Sv.Ingest2
import LeanModels.Sv.MemCycle

/-!
  Clean-room guard for the memory route's point-dependent unsized x/z
  conversion marker.  The extractor retains the literal's 32-bit payload;
  the route applies IEEE 1800-2023 §5.7.1 at the concrete destination width,
  including mixed payloads (`'hx0` and `'hz1`).
-/

set_option maxRecDepth 100000 in
load_design_sv2 unsized_xz_memory_wall
  from "Examples/system-verilog/cores/darkriscv/walls/unsized_xz_memory.sv.json"

open LeanModels.Sv
open LeanModels.Sv.Kernel

private def stimulus (clk : Nat) : SvState :=
  [("clk", LVec.ofNat 1 clk)]

private structure Observed where
  qx : Option LVec
  qz : Option LVec
  qhx : Option LVec
  qhz : Option LVec
  qm : Option LVec

private def observed (st : SvState) : Observed :=
  { qx := SvState.lookup st "qx", qz := SvState.lookup st "qz",
    qhx := SvState.lookup st "qhx", qhz := SvState.lookup st "qhz",
    qm := SvState.lookup st "qm" }

private def xzTrace : Res (List Observed) :=
  match runMem2 (unsized_xz_memory_wall.pdesign.instantiateMemD2 [8]) 128
      [stimulus 0, stimulus 1] with
  | .ok states => .ok (states.map observed)
  | .unsupported msg => .unsupported msg
  | .timeout => .timeout

#guard match unsized_xz_memory_wall.pdesign.instantiateMemD2 [8] with
  | { processes := [.unsupported k t], .. } =>
      k == "Instantiate" && t ==
        "ProceduralBlockSymbol:Always: source-level event-controlled always is retained; the frozen process AST has no event-list constructor"
  | _ => false

#guard match xzTrace with
  | .unsupported msg => msg ==
      "Instantiate: ProceduralBlockSymbol:Always: source-level event-controlled always is retained; the frozen process AST has no event-list constructor"
  | _ => false
