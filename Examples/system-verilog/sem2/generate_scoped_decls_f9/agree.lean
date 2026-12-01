import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
/-! Family F9, IEEE 1800-2023 §§7.4.2, 27.4, and 27.5.
The generate nodes remain source-shaped.  Canonical E resolves the active
conditional-generate declaration scope before evaluating its child nodes. -/
namespace Examples.«system-verilog».sem2.generate_scoped_decls_f9.agree
open LeanModels.Sv LeanModels.Sv.Kernel
set_option maxRecDepth 100000
load_design_sv2 nested from
  "Examples/system-verilog/sem2/generate_scoped_decls_f9/gen_nested_decl_demo.sv.json"
load_design_sv2 mem from
  "Examples/system-verilog/sem2/generate_scoped_decls_f9/gen_if_mem_demo.sv.json"

#guard nested.pdesign.crossCheckFull.1 == []
#guard mem.pdesign.crossCheckFull.1 == []

private def nestedRows : Res (List String) := do
  let d ← PDesign.instantiateCoreMem nested.pdesign [2, 0] 80
  let states ← runCoreMemRows d d.initial
    [[("i_a", .ofNat 2 0)], [("i_a", .ofNat 2 1)],
     [("i_a", .ofNat 2 2)], [("i_a", .lit "x1")],
     [("i_a", .lit "z0")]]
  .ok (states.map fun st => SvState.showSignal (CoreMemState.view d st) "o_y")

#guard nestedRows == .ok ["00", "01", "10", "x1", "z0"]

private def memoryRows (sync : Int) : Res (List String) := do
  let d ← PDesign.instantiateCoreMem mem.pdesign [sync] 80
  let states ← runCoreMemRows d d.initial
    [[("i_clk", .ofNat 1 0), ("i_we", .ofNat 1 0),
      ("i_waddr", .ofNat 2 0), ("i_wdata", .ofNat 8 0),
      ("i_raddr", .ofNat 2 0)],
     [("i_clk", .ofNat 1 1), ("i_we", .ofNat 1 1),
      ("i_waddr", .ofNat 2 1), ("i_wdata", .ofNat 8 0xa5),
      ("i_raddr", .ofNat 2 1)],
     [("i_clk", .ofNat 1 0), ("i_we", .ofNat 1 0),
      ("i_waddr", .ofNat 2 0), ("i_wdata", .ofNat 8 0),
      ("i_raddr", .ofNat 2 1)],
     [("i_clk", .ofNat 1 0), ("i_we", .ofNat 1 1),
      ("i_waddr", .ofNat 2 1), ("i_wdata", .lit "x1z0x1z0"),
      ("i_raddr", .ofNat 2 1)],
     [("i_clk", .ofNat 1 1), ("i_we", .ofNat 1 0),
      ("i_waddr", .ofNat 2 0), ("i_wdata", .ofNat 8 0),
      ("i_raddr", .ofNat 2 1)]]
  .ok (states.map fun st => SvState.showSignal (CoreMemState.view d st) "o_rdata")

#guard memoryRows 0 == .ok ["xxxxxxxx", "10100101", "10100101", "x1z0x1z0", "10100101"]
#guard memoryRows 1 == .ok ["xxxxxxxx", "xxxxxxxx", "xxxxxxxx", "xxxxxxxx", "10100101"]

#guard match PDesign.instantiateCoreMem nested.pdesign [2, 0] 80 with
  | .ok _ => true
  | _ => false
#guard match PDesign.instantiateCoreMem mem.pdesign [0] 80 with
  | .ok _ => true
  | _ => false
#guard match PDesign.instantiateCoreMem mem.pdesign [1] 80 with
  | .ok _ => true
  | _ => false
end Examples.«system-verilog».sem2.generate_scoped_decls_f9.agree
