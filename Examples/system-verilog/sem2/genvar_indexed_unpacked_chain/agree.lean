import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.genvar_indexed_unpacked_chain
open LeanModels.Sv LeanModels.Sv.Kernel
set_option maxRecDepth 100000 in
load_design_sv2 giuc_a from
  "Examples/system-verilog/sem2/genvar_indexed_unpacked_chain/giuc_a.sv.json"
set_option maxRecDepth 100000 in
load_design_sv2 giuc_b from
  "Examples/system-verilog/sem2/genvar_indexed_unpacked_chain/giuc_b.sv.json"

def aRows : Res (List String) := do
  let d ← PDesign.instantiateCoreMem giuc_a.pdesign [8]
  let rows ← runCoreMemRows d d.initial
    [[("clk", .ofNat 1 0)], [("clk", .ofNat 1 1)],
     [("clk", .ofNat 1 0)], [("clk", .ofNat 1 1)]]
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view d s) "q")

def bRows : Res (List String) := do
  let d ← PDesign.instantiateCoreMem giuc_b.pdesign [8, 165]
  let rows ← runCoreMemRows d d.initial
    [[("clk", .ofNat 1 0), ("rstn", .ofNat 1 0), ("en", .ofNat 1 0)],
     [("clk", .ofNat 1 1), ("rstn", .ofNat 1 0), ("en", .ofNat 1 0)],
     [("clk", .ofNat 1 0), ("rstn", .ofNat 1 1), ("en", .ofNat 1 1)],
     [("clk", .ofNat 1 1), ("rstn", .ofNat 1 1), ("en", .ofNat 1 1)]]
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view d s) "state")

#guard match PDesign.instantiateCoreMem giuc_a.pdesign [8] with
  | .ok _ => true
  | _ => false
#guard match aRows with
  | .ok ["xxxxxxxx", "00xxxxxx", "00xxxxxx", "0000xxxx"] => true
  | _ => false
#guard match PDesign.instantiateCoreMem giuc_b.pdesign [8, 165] with
  | .ok _ => true
  | _ => false
#guard match bRows with
  | .ok ["00000001", "00000001", "00000001", "11100101"] => true
  | _ => false
end Examples.«system-verilog».sem2.genvar_indexed_unpacked_chain
