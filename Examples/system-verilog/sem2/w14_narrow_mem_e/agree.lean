import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.w14_narrow_mem_e
open LeanModels.Sv
open LeanModels.Sv.Kernel
load_design_sv2 w14NarrowMem from
  "Examples/system-verilog/sem2/w14_narrow_mem_e/w14_narrow_mem_e.sv.json"
def rows (w : Int) : Res (List String) := do
  let d ← PDesign.instantiateCoreMem w14NarrowMem.pdesign [w, 4]
  let states ← runCoreMemRows d d.initial
    [[("clk", LVec.ofNat 1 1), ("we", LVec.ofNat 1 1), ("addr", LVec.ofNat 2 0), ("wdata", LVec.ofNat w.toNat 1)],
     [("clk", LVec.ofNat 1 0), ("we", LVec.ofNat 1 1), ("addr", LVec.ofNat 2 0), ("wdata", LVec.ofNat w.toNat 1)],
     [("clk", LVec.ofNat 1 0), ("we", LVec.ofNat 1 0), ("addr", LVec.ofNat 2 0), ("wdata", LVec.xVec w.toNat)],
     [("clk", LVec.ofNat 1 1), ("we", LVec.ofNat 1 1), ("addr", LVec.ofNat 2 2), ("wdata", LVec.ofNat w.toNat 3)],
     [("clk", LVec.ofNat 1 0), ("we", LVec.ofNat 1 0), ("addr", LVec.ofNat 2 2), ("wdata", LVec.xVec w.toNat)]]
  .ok (states.map fun s => SvState.showSignal (CoreMemState.view d s) "rdata")
#guard rows 8 == .ok ["00000001", "00000001", "00000001", "00000011", "00000011"]
def narrowRefusal : String := "Resize:target-narrower-than-expression"
#guard match rows 1 with | .unsupported msg => msg == narrowRefusal | _ => false
#guard match rows 3 with | .unsupported msg => msg == narrowRefusal | _ => false
end Examples.«system-verilog».sem2.w14_narrow_mem_e
