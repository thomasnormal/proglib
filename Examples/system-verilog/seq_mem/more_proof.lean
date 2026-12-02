import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel
import LeanModels.Sv.MemCycle

namespace Examples.«system-verilog».seq_mem.more_proof

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 defaultArray from
  "Examples/system-verilog/seq_mem/default_array/default_array.sv.json"
load_design_sv2 rangeFf from
  "Examples/system-verilog/seq_mem/range_ff/range_ff.sv.json"
load_design_sv2 rangePlain from
  "Examples/system-verilog/seq_mem/range_plain/range_plain.sv.json"

private def defaultD : MemDesign2 := defaultArray.pdesign.instantiateMemD2 [8, 4]
private def rangeFfD : MemDesign2 := rangeFf.pdesign.instantiateMemD2 [8, 4]
private def rangePlainD : MemDesign2 := rangePlain.pdesign.instantiateMemD2 [8, 4]

#guard defaultD.memDecls.length == 0
#guard rangeFfD.memDecls.length == 1
#guard rangePlainD.memDecls.length == 0

-- Plain `always` and the C-style [N] spelling retain the source-shaped cell.
#guard match defaultD.processes with
  | [.unsupported k t] => k == "Instantiate" && t ==
      "ProceduralBlockSymbol:Always: source-level event-controlled always is retained; the frozen process AST has no event-list constructor"
  | _ => false

#guard match rangeFfD.processes with
  | [.alwaysFF "clk" (.nbaAssignL (.arrayElem "cells" [.int 0]) (.ident "d")),
      .assign "q" (.arrayElem "cells" [.int 0])] => true
  | _ => false

-- The always_ff route retains its source-shaped memory trace.
#guard match runMem2 rangeFfD 64
    [[("clk", .ofNat 1 0), ("d", .ofNat 8 3)],
     [("clk", .ofNat 1 1), ("d", .ofNat 8 17)],
     [("clk", .ofNat 1 0), ("d", .ofNat 8 34)]] with
  | .ok [s0, s1, s2] =>
      SvState.showSignal s0 "q" == "xxxxxxxx" &&
      SvState.showSignal s1 "q" == "00010001" &&
      SvState.showSignal s2 "q" == "00010001"
  | _ => false

#guard match rangePlainD.processes with
  | [.unsupported k t] => k == "Instantiate" && t ==
      "ProceduralBlockSymbol:Always: source-level event-controlled always is retained; the frozen process AST has no event-list constructor"
  | _ => false

end Examples.«system-verilog».seq_mem.more_proof
