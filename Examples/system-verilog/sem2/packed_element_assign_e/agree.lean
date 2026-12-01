/- Continuous assignments to elements of packed arrays: every route of every row, pinned to the
   simulators (`oracle_xcelium.txt`, Xcelium 26.09-s001; `oracle_iverilog.txt`, Icarus Verilog 13.0).
   Routes: run2 (`instantiateD2` + `run2`; the hierarchical `pea_port` through `X.sem`), the
   memory route (`instantiateMemD2` + `runMem2`), canonical E (`PDesign.instantiateE2`, and
   `instantiateE2H` for `pea_port`: what `runner_ecanon` runs), the loader's `X.e`, and
   `PDesign.instantiateCoreMem`.  Before 2026-12-01 canonical E, `X.e` and
   `instantiateCoreMem` wrote the right-hand side, evaluated at width 1, at bit `index` instead of
   the element's window (`CoreMemDesign.writeScalarBitAssign`, unchanged, no longer called by
   `settleAssignAt`), and every route refused a negative constant `BitSel` label on a target,
   where IEEE 1800-2023 §11.5.1 makes the write a no-op (`instLhsLeaf2V0`).  The `pea_oor_*` rows
   pin out-of-range labels on every route; the last block pins that the two retained old settle
   passes still give the reported wrong value. -/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.MemCycle
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.packed_element_assign_e
open LeanModels.Sv LeanModels.Sv.Kernel

/-- One sampled row: `name=value` per signal, as the harness prints a `CYCLE` line after its number. -/
def line (sigs : List String) (st : SvState) : String :=
  " ".intercalate (sigs.map fun n => n ++ "=" ++ SvState.showSignal st n)

/-- Canonical E, `X.e`, `instantiateCoreMem`: one `step` per stimulus row from the initial state. -/
def coreGo (E : CoreMemDesign) (sigs : List String) :
    CoreMemState → List SvState → Res (List String)
  | _, [] => .ok []
  | s, row :: rest => do
      let s1 ← E.step s row
      let tail ← coreGo E sigs s1 rest
      .ok (line sigs (E.scalar.view s1.scalar) :: tail)

def coreRows (sigs : List String) (r : Res CoreMemDesign) (rows : List SvState) :
    Res (List String) := do
  let E ← r
  let s0 ← E.initialState
  coreGo E sigs s0 rows

/-- The same for a clocked row, as `runner_ecanon` drives it: the clock low first, then per row the
data, the clock high (the sampled state) and the clock low again. -/
def coreGoClk (E : CoreMemDesign) (sigs : List String) (clk : String) :
    CoreMemState → List SvState → Res (List String)
  | _, [] => .ok []
  | s, row :: rest => do
      let s1 ← E.step s row
      let s2 ← E.step s1 [(clk, LVec.lit "1")]
      let s3 ← E.step s2 [(clk, LVec.lit "0")]
      let tail ← coreGoClk E sigs clk s3 rest
      .ok (line sigs (E.scalar.view s2.scalar) :: tail)

def coreRowsClk (clk : String) (sigs : List String) (r : Res CoreMemDesign) (rows : List SvState) :
    Res (List String) := do
  let E ← r
  let s0 ← E.initialState
  let s0 ← E.step s0 [(clk, LVec.lit "0")]
  coreGoClk E sigs clk s0 rows

/-- run2 on `instantiateD2`, source-order schedule. -/
def run2Rows (sigs : List String) (d : Design2) (rows : List SvState) : Res (List String) := do
  let sts ← run2 d σ_src 2000 rows
  .ok (sts.map (line sigs))

/-- The memory route on `instantiateMemD2`. -/
def mem2Rows (sigs : List String) (d : MemDesign2) (rows : List SvState) : Res (List String) := do
  let sts ← runMem2 d 2000 rows
  .ok (sts.map (line sigs))

/-- The memory route on a clocked row, as `runner_mem2` drives it (`memStep` per action). -/
def mem2GoClk (d : MemDesign2) (sigs : List String) (clk : String) :
    MemCycleState → List SvState → Res (List String)
  | _, [] => .ok []
  | s, row :: rest => do
      let s1 ← memStep d 1000 row s
      let s2 ← memStep d 1000 [(clk, LVec.lit "1")] s1
      let s3 ← memStep d 1000 [(clk, LVec.lit "0")] s2
      let tail ← mem2GoClk d sigs clk s3 rest
      .ok (line sigs s2.scalar :: tail)

def mem2RowsClk (clk : String) (sigs : List String) (d : MemDesign2) (rows : List SvState) :
    Res (List String) := do
  let s0 ← d.initStateRes
  let s0 ← runMemInitial d 1000 s0
  let s0 ← memStep d 1000 [(clk, LVec.lit "0")] s0
  mem2GoClk d sigs clk s0 rows

/-- A refusal whose message starts with `p`. -/
def refuses (p : String) : Res (List String) → Bool
  | .unsupported m => m.startsWith p
  | _ => false

set_option maxRecDepth 100000 in
load_design_sv2 pea_2d from
  "Examples/system-verilog/sem2/packed_element_assign_e/pea_2d.sv.json"
set_option maxRecDepth 100000 in
load_design_sv2 pea_3d from
  "Examples/system-verilog/sem2/packed_element_assign_e/pea_3d.sv.json"
set_option maxRecDepth 100000 in
load_design_sv2 pea_3d_cell from
  "Examples/system-verilog/sem2/packed_element_assign_e/pea_3d_cell.sv.json"
set_option maxRecDepth 100000 in
load_design_sv2 pea_ranges from
  "Examples/system-verilog/sem2/packed_element_assign_e/pea_ranges.sv.json"
set_option maxRecDepth 100000 in
load_design_sv2 pea_bits from
  "Examples/system-verilog/sem2/packed_element_assign_e/pea_bits.sv.json"
set_option maxRecDepth 100000 in
load_design_sv2 pea_add from
  "Examples/system-verilog/sem2/packed_element_assign_e/pea_add.sv.json"
set_option maxRecDepth 100000 in
load_design_sv2 pea_partial from
  "Examples/system-verilog/sem2/packed_element_assign_e/pea_partial.sv.json"
set_option maxRecDepth 100000 in
load_design_sv2 pea_partial_net from
  "Examples/system-verilog/sem2/packed_element_assign_e/pea_partial_net.sv.json"
set_option maxRecDepth 100000 in
load_design_sv2 pea_oob from
  "Examples/system-verilog/sem2/packed_element_assign_e/pea_oob.sv.json"
-- `pea_xidx`: the loader refuses it at its driver check (an x or z label counts as a driver of
-- every element); canonical E's runner (`loadHierString`, no driver check) runs it: row
-- `pea_xidx` of `harness/sv/cases2.json` under `--backend ecanon`.
/--
error: load_design_sv2: 'Examples/system-verilog/sem2/packed_element_assign_e/pea_xidx.sv.json' REFUSED — at the defaults, signal 'o_y' of module 'pea_xidx' has two continuous drivers on one bit at this parameter point (its own `assign`s, generate-loop ones included, and its instances' output ports count alike): net resolution (IEEE 1800-2023 §28.12) and the multiple-driver rules (§10.3.2) are outside the tier, so several drivers of one bit are never ordered (`PortConn:driver`, `driversOk`)
-/
#guard_msgs (whitespace := lax) in
set_option maxRecDepth 100000 in
load_design_sv2 pea_xidx from
  "Examples/system-verilog/sem2/packed_element_assign_e/pea_xidx.sv.json"
set_option maxRecDepth 100000 in
load_design_sv2 pea_neg from
  "Examples/system-verilog/sem2/packed_element_assign_e/pea_neg.sv.json"
set_option maxRecDepth 100000 in
load_design_sv2 pea_neg1 from
  "Examples/system-verilog/sem2/packed_element_assign_e/pea_neg1.sv.json"
set_option maxRecDepth 100000 in
load_design_sv2 pea_xlabel from
  "Examples/system-verilog/sem2/packed_element_assign_e/pea_xlabel.sv.json"
set_option maxRecDepth 100000 in
load_design_sv2 pea_port from
  "Examples/system-verilog/sem2/packed_element_assign_e/pea_port.sv.json"
set_option maxRecDepth 100000 in
load_design_sv2 pea_param from
  "Examples/system-verilog/sem2/packed_element_assign_e/pea_param.sv.json"
set_option maxRecDepth 100000 in
load_design_sv2 pea_param_nz from
  "Examples/system-verilog/sem2/packed_element_assign_e/pea_param_nz.sv.json"
set_option maxRecDepth 100000 in
load_design_sv2 pea_oor_bits from
  "Examples/system-verilog/sem2/packed_element_assign_e/pea_oor_bits.sv.json"
set_option maxRecDepth 100000 in
load_design_sv2 pea_oor_param from
  "Examples/system-verilog/sem2/packed_element_assign_e/pea_oor_param.sv.json"
set_option maxRecDepth 100000 in
load_design_sv2 pea_oor_lit from
  "Examples/system-verilog/sem2/packed_element_assign_e/pea_oor_lit.sv.json"
set_option maxRecDepth 100000 in
load_design_sv2 pea_oor_comb from
  "Examples/system-verilog/sem2/packed_element_assign_e/pea_oor_comb.sv.json"
set_option maxRecDepth 100000 in
load_design_sv2 pea_oor_ff from
  "Examples/system-verilog/sem2/packed_element_assign_e/pea_oor_ff.sv.json"
set_option maxRecDepth 100000 in
load_design_sv2 pea_oor_read from
  "Examples/system-verilog/sem2/packed_element_assign_e/pea_oor_read.sv.json"
set_option maxRecDepth 100000 in
load_design_sv2 pea_oor_read_neg from
  "Examples/system-verilog/sem2/packed_element_assign_e/pea_oor_read_neg.sv.json"

/-! `pea_2d`: Xcelium gives i_a=101011 o_y=101011 | i_a=010110 o_y=010110 | i_a=1x0z11 o_y=1x0z11 | i_a=zzzxxx o_y=zzzxxx; Icarus agrees. -/
#guard run2Rows ["i_a", "o_y"] (pea_2d.pdesign.instantiateD2 []) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "010110")], [("i_a", LVec.lit "1x0z11")], [("i_a", LVec.lit "zzzxxx")]] ==
  .ok ["i_a=101011 o_y=101011", "i_a=010110 o_y=010110", "i_a=1x0z11 o_y=1x0z11", "i_a=zzzxxx o_y=zzzxxx"]
#guard mem2Rows ["i_a", "o_y"] (pea_2d.pdesign.instantiateMemD2 []) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "010110")], [("i_a", LVec.lit "1x0z11")], [("i_a", LVec.lit "zzzxxx")]] ==
  .ok ["i_a=101011 o_y=101011", "i_a=010110 o_y=010110", "i_a=1x0z11 o_y=1x0z11", "i_a=zzzxxx o_y=zzzxxx"]
#guard coreRows ["i_a", "o_y"] (PDesign.instantiateE2 pea_2d.pdesign []) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "010110")], [("i_a", LVec.lit "1x0z11")], [("i_a", LVec.lit "zzzxxx")]] ==
  .ok ["i_a=101011 o_y=101011", "i_a=010110 o_y=010110", "i_a=1x0z11 o_y=1x0z11", "i_a=zzzxxx o_y=zzzxxx"]
#guard coreRows ["i_a", "o_y"] (pea_2d.e) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "010110")], [("i_a", LVec.lit "1x0z11")], [("i_a", LVec.lit "zzzxxx")]] ==
  .ok ["i_a=101011 o_y=101011", "i_a=010110 o_y=010110", "i_a=1x0z11 o_y=1x0z11", "i_a=zzzxxx o_y=zzzxxx"]
#guard coreRows ["i_a", "o_y"] (PDesign.instantiateCoreMem pea_2d.pdesign []) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "010110")], [("i_a", LVec.lit "1x0z11")], [("i_a", LVec.lit "zzzxxx")]] ==
  .ok ["i_a=101011 o_y=101011", "i_a=010110 o_y=010110", "i_a=1x0z11 o_y=1x0z11", "i_a=zzzxxx o_y=zzzxxx"]

/-! `pea_3d`: Xcelium gives i_a=110001011101 o_y=100010110001 | i_a=1x0z11000011 o_y=1111001x0z11 | i_a=000000000111 o_y=111000000000; Icarus agrees. -/
#guard run2Rows ["i_a", "o_y"] (pea_3d.pdesign.instantiateD2 []) [[("i_a", LVec.lit "110001011101")], [("i_a", LVec.lit "1x0z11000011")], [("i_a", LVec.lit "000000000111")]] ==
  .ok ["i_a=110001011101 o_y=100010110001", "i_a=1x0z11000011 o_y=1111001x0z11", "i_a=000000000111 o_y=111000000000"]
#guard mem2Rows ["i_a", "o_y"] (pea_3d.pdesign.instantiateMemD2 []) [[("i_a", LVec.lit "110001011101")], [("i_a", LVec.lit "1x0z11000011")], [("i_a", LVec.lit "000000000111")]] ==
  .ok ["i_a=110001011101 o_y=100010110001", "i_a=1x0z11000011 o_y=1111001x0z11", "i_a=000000000111 o_y=111000000000"]
#guard coreRows ["i_a", "o_y"] (PDesign.instantiateE2 pea_3d.pdesign []) [[("i_a", LVec.lit "110001011101")], [("i_a", LVec.lit "1x0z11000011")], [("i_a", LVec.lit "000000000111")]] ==
  .ok ["i_a=110001011101 o_y=100010110001", "i_a=1x0z11000011 o_y=1111001x0z11", "i_a=000000000111 o_y=111000000000"]
#guard coreRows ["i_a", "o_y"] (pea_3d.e) [[("i_a", LVec.lit "110001011101")], [("i_a", LVec.lit "1x0z11000011")], [("i_a", LVec.lit "000000000111")]] ==
  .ok ["i_a=110001011101 o_y=100010110001", "i_a=1x0z11000011 o_y=1111001x0z11", "i_a=000000000111 o_y=111000000000"]
#guard coreRows ["i_a", "o_y"] (PDesign.instantiateCoreMem pea_3d.pdesign []) [[("i_a", LVec.lit "110001011101")], [("i_a", LVec.lit "1x0z11000011")], [("i_a", LVec.lit "000000000111")]] ==
  .ok ["i_a=110001011101 o_y=100010110001", "i_a=1x0z11000011 o_y=1111001x0z11", "i_a=000000000111 o_y=111000000000"]

/-! `pea_3d_cell`: Xcelium gives i_a=110001011101 o_y=101011001110 | i_a=1x0z11000011 o_y=011000z111x0 | i_a=000000000111 o_y=111000000000; Icarus agrees. -/
#guard run2Rows ["i_a", "o_y"] (pea_3d_cell.pdesign.instantiateD2 []) [[("i_a", LVec.lit "110001011101")], [("i_a", LVec.lit "1x0z11000011")], [("i_a", LVec.lit "000000000111")]] ==
  .ok ["i_a=110001011101 o_y=101011001110", "i_a=1x0z11000011 o_y=011000z111x0", "i_a=000000000111 o_y=111000000000"]
-- mem2 refuses this row loudly
#guard refuses "array target 'o_y' has rank outside the one-cell fragment"
  (mem2Rows ["i_a", "o_y"] (pea_3d_cell.pdesign.instantiateMemD2 []) [[("i_a", LVec.lit "110001011101")], [("i_a", LVec.lit "1x0z11000011")], [("i_a", LVec.lit "000000000111")]])
-- E refuses this row loudly
#guard refuses "10.3: packed or multi-rank continuous memory target is outside this slice"
  (coreRows ["i_a", "o_y"] (PDesign.instantiateE2 pea_3d_cell.pdesign []) [[("i_a", LVec.lit "110001011101")], [("i_a", LVec.lit "1x0z11000011")], [("i_a", LVec.lit "000000000111")]])
-- X.e refuses this row loudly
#guard refuses "10.3: packed or multi-rank continuous memory target is outside this slice"
  (coreRows ["i_a", "o_y"] (pea_3d_cell.e) [[("i_a", LVec.lit "110001011101")], [("i_a", LVec.lit "1x0z11000011")], [("i_a", LVec.lit "000000000111")]])
-- D refuses this row loudly
#guard refuses "10.3: packed or multi-rank continuous memory target is outside this slice"
  (coreRows ["i_a", "o_y"] (PDesign.instantiateCoreMem pea_3d_cell.pdesign []) [[("i_a", LVec.lit "110001011101")], [("i_a", LVec.lit "1x0z11000011")], [("i_a", LVec.lit "000000000111")]])

/-! `pea_ranges`: Xcelium gives i_a=101011 o_asc=011101 o_nz=101011 o_ascnz=101011 | i_a=010110 o_asc=110010 o_nz=010110 o_ascnz=010110 | i_a=1x0z11 o_asc=z111x0 o_nz=1x0z11 o_ascnz=1x0z11 | i_a=zzzxxx o_asc=xxxzzz o_nz=zzzxxx o_ascnz=zzzxxx; Icarus agrees. -/
#guard run2Rows ["i_a", "o_asc", "o_nz", "o_ascnz"] (pea_ranges.pdesign.instantiateD2 []) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "010110")], [("i_a", LVec.lit "1x0z11")], [("i_a", LVec.lit "zzzxxx")]] ==
  .ok ["i_a=101011 o_asc=011101 o_nz=101011 o_ascnz=101011", "i_a=010110 o_asc=110010 o_nz=010110 o_ascnz=010110", "i_a=1x0z11 o_asc=z111x0 o_nz=1x0z11 o_ascnz=1x0z11", "i_a=zzzxxx o_asc=xxxzzz o_nz=zzzxxx o_ascnz=zzzxxx"]
#guard mem2Rows ["i_a", "o_asc", "o_nz", "o_ascnz"] (pea_ranges.pdesign.instantiateMemD2 []) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "010110")], [("i_a", LVec.lit "1x0z11")], [("i_a", LVec.lit "zzzxxx")]] ==
  .ok ["i_a=101011 o_asc=011101 o_nz=101011 o_ascnz=101011", "i_a=010110 o_asc=110010 o_nz=010110 o_ascnz=010110", "i_a=1x0z11 o_asc=z111x0 o_nz=1x0z11 o_ascnz=1x0z11", "i_a=zzzxxx o_asc=xxxzzz o_nz=zzzxxx o_ascnz=zzzxxx"]
#guard coreRows ["i_a", "o_asc", "o_nz", "o_ascnz"] (PDesign.instantiateE2 pea_ranges.pdesign []) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "010110")], [("i_a", LVec.lit "1x0z11")], [("i_a", LVec.lit "zzzxxx")]] ==
  .ok ["i_a=101011 o_asc=011101 o_nz=101011 o_ascnz=101011", "i_a=010110 o_asc=110010 o_nz=010110 o_ascnz=010110", "i_a=1x0z11 o_asc=z111x0 o_nz=1x0z11 o_ascnz=1x0z11", "i_a=zzzxxx o_asc=xxxzzz o_nz=zzzxxx o_ascnz=zzzxxx"]
#guard coreRows ["i_a", "o_asc", "o_nz", "o_ascnz"] (pea_ranges.e) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "010110")], [("i_a", LVec.lit "1x0z11")], [("i_a", LVec.lit "zzzxxx")]] ==
  .ok ["i_a=101011 o_asc=011101 o_nz=101011 o_ascnz=101011", "i_a=010110 o_asc=110010 o_nz=010110 o_ascnz=010110", "i_a=1x0z11 o_asc=z111x0 o_nz=1x0z11 o_ascnz=1x0z11", "i_a=zzzxxx o_asc=xxxzzz o_nz=zzzxxx o_ascnz=zzzxxx"]
#guard coreRows ["i_a", "o_asc", "o_nz", "o_ascnz"] (PDesign.instantiateCoreMem pea_ranges.pdesign []) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "010110")], [("i_a", LVec.lit "1x0z11")], [("i_a", LVec.lit "zzzxxx")]] ==
  .ok ["i_a=101011 o_asc=011101 o_nz=101011 o_ascnz=101011", "i_a=010110 o_asc=110010 o_nz=010110 o_ascnz=010110", "i_a=1x0z11 o_asc=z111x0 o_nz=1x0z11 o_ascnz=1x0z11", "i_a=zzzxxx o_asc=xxxzzz o_nz=zzzxxx o_ascnz=zzzxxx"]

/-! `pea_bits`: Xcelium gives a=1011 v=1xxx1xx1 w=0xx1 u=1x1x | a=0110 v=0xxx1xx0 w=1xx0 u=0x1x | a=x1z0 v=xxxxzxx0 w=1xx0 u=xxzx; Icarus gives z for x here (declared in cases2.json). -/
#guard run2Rows ["a", "v", "w", "u"] (pea_bits.pdesign.instantiateD2 []) [[("a", LVec.lit "1011")], [("a", LVec.lit "0110")], [("a", LVec.lit "x1z0")]] ==
  .ok ["a=1011 v=1xxx1xx1 w=0xx1 u=1x1x", "a=0110 v=0xxx1xx0 w=1xx0 u=0x1x", "a=x1z0 v=xxxxzxx0 w=1xx0 u=xxzx"]
#guard mem2Rows ["a", "v", "w", "u"] (pea_bits.pdesign.instantiateMemD2 []) [[("a", LVec.lit "1011")], [("a", LVec.lit "0110")], [("a", LVec.lit "x1z0")]] ==
  .ok ["a=1011 v=1xxx1xx1 w=0xx1 u=1x1x", "a=0110 v=0xxx1xx0 w=1xx0 u=0x1x", "a=x1z0 v=xxxxzxx0 w=1xx0 u=xxzx"]
#guard coreRows ["a", "v", "w", "u"] (PDesign.instantiateE2 pea_bits.pdesign []) [[("a", LVec.lit "1011")], [("a", LVec.lit "0110")], [("a", LVec.lit "x1z0")]] ==
  .ok ["a=1011 v=1xxx1xx1 w=0xx1 u=1x1x", "a=0110 v=0xxx1xx0 w=1xx0 u=0x1x", "a=x1z0 v=xxxxzxx0 w=1xx0 u=xxzx"]
#guard coreRows ["a", "v", "w", "u"] (pea_bits.e) [[("a", LVec.lit "1011")], [("a", LVec.lit "0110")], [("a", LVec.lit "x1z0")]] ==
  .ok ["a=1011 v=1xxx1xx1 w=0xx1 u=1x1x", "a=0110 v=0xxx1xx0 w=1xx0 u=0x1x", "a=x1z0 v=xxxxzxx0 w=1xx0 u=xxzx"]
#guard coreRows ["a", "v", "w", "u"] (PDesign.instantiateCoreMem pea_bits.pdesign []) [[("a", LVec.lit "1011")], [("a", LVec.lit "0110")], [("a", LVec.lit "x1z0")]] ==
  .ok ["a=1011 v=1xxx1xx1 w=0xx1 u=1x1x", "a=0110 v=0xxx1xx0 w=1xx0 u=0x1x", "a=x1z0 v=xxxxzxx0 w=1xx0 u=xxzx"]

/-! `pea_add`: Xcelium gives a=111 b=001 o_y=000000 o_w=01001000 | a=101 b=110 o_y=001011 o_w=01011011 | a=011 b=011 o_y=011110 o_w=00110110 | a=x01 b=001 o_y=0xxxxx o_w=0xxxxxxx | a=010 b=z00 o_y=0xxxxx o_w=0xxxxxxx; Icarus agrees. -/
#guard run2Rows ["a", "b", "o_y", "o_w"] (pea_add.pdesign.instantiateD2 []) [[("a", LVec.lit "111"), ("b", LVec.lit "001")], [("a", LVec.lit "101"), ("b", LVec.lit "110")], [("a", LVec.lit "011"), ("b", LVec.lit "011")], [("a", LVec.lit "x01"), ("b", LVec.lit "001")], [("a", LVec.lit "010"), ("b", LVec.lit "z00")]] ==
  .ok ["a=111 b=001 o_y=000000 o_w=01001000", "a=101 b=110 o_y=001011 o_w=01011011", "a=011 b=011 o_y=011110 o_w=00110110", "a=x01 b=001 o_y=0xxxxx o_w=0xxxxxxx", "a=010 b=z00 o_y=0xxxxx o_w=0xxxxxxx"]
#guard mem2Rows ["a", "b", "o_y", "o_w"] (pea_add.pdesign.instantiateMemD2 []) [[("a", LVec.lit "111"), ("b", LVec.lit "001")], [("a", LVec.lit "101"), ("b", LVec.lit "110")], [("a", LVec.lit "011"), ("b", LVec.lit "011")], [("a", LVec.lit "x01"), ("b", LVec.lit "001")], [("a", LVec.lit "010"), ("b", LVec.lit "z00")]] ==
  .ok ["a=111 b=001 o_y=000000 o_w=01001000", "a=101 b=110 o_y=001011 o_w=01011011", "a=011 b=011 o_y=011110 o_w=00110110", "a=x01 b=001 o_y=0xxxxx o_w=0xxxxxxx", "a=010 b=z00 o_y=0xxxxx o_w=0xxxxxxx"]
#guard coreRows ["a", "b", "o_y", "o_w"] (PDesign.instantiateE2 pea_add.pdesign []) [[("a", LVec.lit "111"), ("b", LVec.lit "001")], [("a", LVec.lit "101"), ("b", LVec.lit "110")], [("a", LVec.lit "011"), ("b", LVec.lit "011")], [("a", LVec.lit "x01"), ("b", LVec.lit "001")], [("a", LVec.lit "010"), ("b", LVec.lit "z00")]] ==
  .ok ["a=111 b=001 o_y=000000 o_w=01001000", "a=101 b=110 o_y=001011 o_w=01011011", "a=011 b=011 o_y=011110 o_w=00110110", "a=x01 b=001 o_y=0xxxxx o_w=0xxxxxxx", "a=010 b=z00 o_y=0xxxxx o_w=0xxxxxxx"]
#guard coreRows ["a", "b", "o_y", "o_w"] (pea_add.e) [[("a", LVec.lit "111"), ("b", LVec.lit "001")], [("a", LVec.lit "101"), ("b", LVec.lit "110")], [("a", LVec.lit "011"), ("b", LVec.lit "011")], [("a", LVec.lit "x01"), ("b", LVec.lit "001")], [("a", LVec.lit "010"), ("b", LVec.lit "z00")]] ==
  .ok ["a=111 b=001 o_y=000000 o_w=01001000", "a=101 b=110 o_y=001011 o_w=01011011", "a=011 b=011 o_y=011110 o_w=00110110", "a=x01 b=001 o_y=0xxxxx o_w=0xxxxxxx", "a=010 b=z00 o_y=0xxxxx o_w=0xxxxxxx"]
#guard coreRows ["a", "b", "o_y", "o_w"] (PDesign.instantiateCoreMem pea_add.pdesign []) [[("a", LVec.lit "111"), ("b", LVec.lit "001")], [("a", LVec.lit "101"), ("b", LVec.lit "110")], [("a", LVec.lit "011"), ("b", LVec.lit "011")], [("a", LVec.lit "x01"), ("b", LVec.lit "001")], [("a", LVec.lit "010"), ("b", LVec.lit "z00")]] ==
  .ok ["a=111 b=001 o_y=000000 o_w=01001000", "a=101 b=110 o_y=001011 o_w=01011011", "a=011 b=011 o_y=011110 o_w=00110110", "a=x01 b=001 o_y=0xxxxx o_w=0xxxxxxx", "a=010 b=z00 o_y=0xxxxx o_w=0xxxxxxx"]

/-! `pea_partial`: Xcelium gives d=101 o_v=xxx101xxx o_w=xxxx0101 | d=0x1 o_v=xxx0x1xxx o_w=xxxx00x1 | d=z10 o_v=xxxz10xxx o_w=xxxx0z10; Icarus gives z for x here (declared in cases2.json). -/
#guard run2Rows ["d", "o_v", "o_w"] (pea_partial.pdesign.instantiateD2 []) [[("d", LVec.lit "101")], [("d", LVec.lit "0x1")], [("d", LVec.lit "z10")]] ==
  .ok ["d=101 o_v=xxx101xxx o_w=xxxx0101", "d=0x1 o_v=xxx0x1xxx o_w=xxxx00x1", "d=z10 o_v=xxxz10xxx o_w=xxxx0z10"]
#guard mem2Rows ["d", "o_v", "o_w"] (pea_partial.pdesign.instantiateMemD2 []) [[("d", LVec.lit "101")], [("d", LVec.lit "0x1")], [("d", LVec.lit "z10")]] ==
  .ok ["d=101 o_v=xxx101xxx o_w=xxxx0101", "d=0x1 o_v=xxx0x1xxx o_w=xxxx00x1", "d=z10 o_v=xxxz10xxx o_w=xxxx0z10"]
#guard coreRows ["d", "o_v", "o_w"] (PDesign.instantiateE2 pea_partial.pdesign []) [[("d", LVec.lit "101")], [("d", LVec.lit "0x1")], [("d", LVec.lit "z10")]] ==
  .ok ["d=101 o_v=xxx101xxx o_w=xxxx0101", "d=0x1 o_v=xxx0x1xxx o_w=xxxx00x1", "d=z10 o_v=xxxz10xxx o_w=xxxx0z10"]
#guard coreRows ["d", "o_v", "o_w"] (pea_partial.e) [[("d", LVec.lit "101")], [("d", LVec.lit "0x1")], [("d", LVec.lit "z10")]] ==
  .ok ["d=101 o_v=xxx101xxx o_w=xxxx0101", "d=0x1 o_v=xxx0x1xxx o_w=xxxx00x1", "d=z10 o_v=xxxz10xxx o_w=xxxx0z10"]
#guard coreRows ["d", "o_v", "o_w"] (PDesign.instantiateCoreMem pea_partial.pdesign []) [[("d", LVec.lit "101")], [("d", LVec.lit "0x1")], [("d", LVec.lit "z10")]] ==
  .ok ["d=101 o_v=xxx101xxx o_w=xxxx0101", "d=0x1 o_v=xxx0x1xxx o_w=xxxx00x1", "d=z10 o_v=xxxz10xxx o_w=xxxx0z10"]

/-! `pea_partial_net`: Xcelium gives d=101 o_n=010zzzzzz | d=0x1 o_n=1x0zzzzzz | d=z10 o_n=x01zzzzzz; Icarus agrees. -/
-- run2 refuses this row loudly
#guard refuses "unsupported process 'AssignL'"
  (run2Rows ["d", "o_n"] (pea_partial_net.pdesign.instantiateD2 []) [[("d", LVec.lit "101")], [("d", LVec.lit "0x1")], [("d", LVec.lit "z10")]])
-- mem2 refuses this row loudly
#guard refuses "Instantiate: memory cycle route does not yet admit unsupported module members"
  (mem2Rows ["d", "o_n"] (pea_partial_net.pdesign.instantiateMemD2 []) [[("d", LVec.lit "101")], [("d", LVec.lit "0x1")], [("d", LVec.lit "z10")]])
-- E refuses this row loudly
#guard refuses "E memory route does not yet admit module member 'PortSymbol:net-z' (o_n)"
  (coreRows ["d", "o_n"] (PDesign.instantiateE2 pea_partial_net.pdesign []) [[("d", LVec.lit "101")], [("d", LVec.lit "0x1")], [("d", LVec.lit "z10")]])
-- X.e refuses this row loudly
#guard refuses "E memory route does not yet admit module member 'PortSymbol:net-z' (o_n)"
  (coreRows ["d", "o_n"] (pea_partial_net.e) [[("d", LVec.lit "101")], [("d", LVec.lit "0x1")], [("d", LVec.lit "z10")]])
-- D refuses this row loudly
#guard refuses "E memory route does not yet admit module member 'PortSymbol:net-z' (o_n)"
  (coreRows ["d", "o_n"] (PDesign.instantiateCoreMem pea_partial_net.pdesign []) [[("d", LVec.lit "101")], [("d", LVec.lit "0x1")], [("d", LVec.lit "z10")]])

/-! `pea_oob`: Xcelium gives i_a=101011 o_y=xxx011 | i_a=010110 o_y=xxx110 | i_a=1x0z11 o_y=xxxz11 | i_a=zzzxxx o_y=xxxxxx; Icarus rejects the source. -/
#guard run2Rows ["i_a", "o_y"] (pea_oob.pdesign.instantiateD2 []) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "010110")], [("i_a", LVec.lit "1x0z11")], [("i_a", LVec.lit "zzzxxx")]] ==
  .ok ["i_a=101011 o_y=xxx011", "i_a=010110 o_y=xxx110", "i_a=1x0z11 o_y=xxxz11", "i_a=zzzxxx o_y=xxxxxx"]
#guard mem2Rows ["i_a", "o_y"] (pea_oob.pdesign.instantiateMemD2 []) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "010110")], [("i_a", LVec.lit "1x0z11")], [("i_a", LVec.lit "zzzxxx")]] ==
  .ok ["i_a=101011 o_y=xxx011", "i_a=010110 o_y=xxx110", "i_a=1x0z11 o_y=xxxz11", "i_a=zzzxxx o_y=xxxxxx"]
#guard coreRows ["i_a", "o_y"] (PDesign.instantiateE2 pea_oob.pdesign []) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "010110")], [("i_a", LVec.lit "1x0z11")], [("i_a", LVec.lit "zzzxxx")]] ==
  .ok ["i_a=101011 o_y=xxx011", "i_a=010110 o_y=xxx110", "i_a=1x0z11 o_y=xxxz11", "i_a=zzzxxx o_y=xxxxxx"]
#guard coreRows ["i_a", "o_y"] (pea_oob.e) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "010110")], [("i_a", LVec.lit "1x0z11")], [("i_a", LVec.lit "zzzxxx")]] ==
  .ok ["i_a=101011 o_y=xxx011", "i_a=010110 o_y=xxx110", "i_a=1x0z11 o_y=xxxz11", "i_a=zzzxxx o_y=xxxxxx"]
#guard coreRows ["i_a", "o_y"] (PDesign.instantiateCoreMem pea_oob.pdesign []) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "010110")], [("i_a", LVec.lit "1x0z11")], [("i_a", LVec.lit "zzzxxx")]] ==
  .ok ["i_a=101011 o_y=xxx011", "i_a=010110 o_y=xxx110", "i_a=1x0z11 o_y=xxxz11", "i_a=zzzxxx o_y=xxxxxx"]

/-! `pea_neg`: Xcelium gives i_a=101011 o_y=xxx011 | i_a=1x0z11 o_y=xxxz11; Icarus rejects the source. -/
#guard run2Rows ["i_a", "o_y"] (pea_neg.pdesign.instantiateD2 []) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "1x0z11")]] ==
  .ok ["i_a=101011 o_y=xxx011", "i_a=1x0z11 o_y=xxxz11"]
#guard mem2Rows ["i_a", "o_y"] (pea_neg.pdesign.instantiateMemD2 []) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "1x0z11")]] ==
  .ok ["i_a=101011 o_y=xxx011", "i_a=1x0z11 o_y=xxxz11"]
#guard coreRows ["i_a", "o_y"] (PDesign.instantiateE2 pea_neg.pdesign []) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "1x0z11")]] ==
  .ok ["i_a=101011 o_y=xxx011", "i_a=1x0z11 o_y=xxxz11"]
#guard coreRows ["i_a", "o_y"] (pea_neg.e) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "1x0z11")]] ==
  .ok ["i_a=101011 o_y=xxx011", "i_a=1x0z11 o_y=xxxz11"]
#guard coreRows ["i_a", "o_y"] (PDesign.instantiateCoreMem pea_neg.pdesign []) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "1x0z11")]] ==
  .ok ["i_a=101011 o_y=xxx011", "i_a=1x0z11 o_y=xxxz11"]

/-! `pea_neg1`: Xcelium gives a=1011 v=xxxxxxx1 | a=x1z0 v=xxxxxxxz; Icarus rejects the source. -/
#guard run2Rows ["a", "v"] (pea_neg1.pdesign.instantiateD2 []) [[("a", LVec.lit "1011")], [("a", LVec.lit "x1z0")]] ==
  .ok ["a=1011 v=xxxxxxx1", "a=x1z0 v=xxxxxxxz"]
#guard mem2Rows ["a", "v"] (pea_neg1.pdesign.instantiateMemD2 []) [[("a", LVec.lit "1011")], [("a", LVec.lit "x1z0")]] ==
  .ok ["a=1011 v=xxxxxxx1", "a=x1z0 v=xxxxxxxz"]
#guard coreRows ["a", "v"] (PDesign.instantiateE2 pea_neg1.pdesign []) [[("a", LVec.lit "1011")], [("a", LVec.lit "x1z0")]] ==
  .ok ["a=1011 v=xxxxxxx1", "a=x1z0 v=xxxxxxxz"]
#guard coreRows ["a", "v"] (pea_neg1.e) [[("a", LVec.lit "1011")], [("a", LVec.lit "x1z0")]] ==
  .ok ["a=1011 v=xxxxxxx1", "a=x1z0 v=xxxxxxxz"]
#guard coreRows ["a", "v"] (PDesign.instantiateCoreMem pea_neg1.pdesign []) [[("a", LVec.lit "1011")], [("a", LVec.lit "x1z0")]] ==
  .ok ["a=1011 v=xxxxxxx1", "a=x1z0 v=xxxxxxxz"]

/-! `pea_xlabel`: Xcelium gives i_a=101011 o_d=xxx011 | i_a=1x0z11 o_d=xxxz11; Icarus gives z for x here (a refusal row: the harness runs no simulator on it). -/
-- run2 refuses this row loudly
#guard refuses "unsupported process 'AssignL'"
  (run2Rows ["i_a", "o_d"] (pea_xlabel.pdesign.instantiateD2 [(3 : Int)]) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "1x0z11")]])
-- mem2 refuses this row loudly
#guard refuses "memory target 'o_d' is not declared"
  (mem2Rows ["i_a", "o_d"] (pea_xlabel.pdesign.instantiateMemD2 [(3 : Int)]) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "1x0z11")]])
-- E refuses this row loudly
#guard refuses "11.5.1: scalar select target: x/z literal in a constant context"
  (coreRows ["i_a", "o_d"] (PDesign.instantiateE2 pea_xlabel.pdesign [(3 : Int)]) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "1x0z11")]])
-- X.e refuses this row loudly
#guard refuses "11.5.1: scalar select target: x/z literal in a constant context"
  (coreRows ["i_a", "o_d"] (pea_xlabel.e 3) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "1x0z11")]])
-- D refuses this row loudly
#guard refuses "11.5.1: scalar select target: x/z literal in a constant context"
  (coreRows ["i_a", "o_d"] (PDesign.instantiateCoreMem pea_xlabel.pdesign [(3 : Int)]) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "1x0z11")]])

/-! `pea_port`: Xcelium gives i_a=101011 o_y=010100 | i_a=010110 o_y=101001 | i_a=1x0z11 o_y=0x1x00 | i_a=zzzxxx o_y=xxxxxx; Icarus agrees. -/
#guard run2Rows ["i_a", "o_y"] pea_port.sem [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "010110")], [("i_a", LVec.lit "1x0z11")], [("i_a", LVec.lit "zzzxxx")]] ==
  .ok ["i_a=101011 o_y=010100", "i_a=010110 o_y=101001", "i_a=1x0z11 o_y=0x1x00", "i_a=zzzxxx o_y=xxxxxx"]
-- mem2 refuses this row loudly
#guard refuses "Instance: module instance 'u0' of 'pea_port_child' outside the memory cycle route"
  (mem2Rows ["i_a", "o_y"] (pea_port.pdesign.instantiateMemD2 []) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "010110")], [("i_a", LVec.lit "1x0z11")], [("i_a", LVec.lit "zzzxxx")]])
#guard coreRows ["i_a", "o_y"] (PDesign.instantiateE2H pea_port.pdesign pea_port.plib []) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "010110")], [("i_a", LVec.lit "1x0z11")], [("i_a", LVec.lit "zzzxxx")]] ==
  .ok ["i_a=101011 o_y=010100", "i_a=010110 o_y=101001", "i_a=1x0z11 o_y=0x1x00", "i_a=zzzxxx o_y=xxxxxx"]
#guard coreRows ["i_a", "o_y"] (pea_port.e) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "010110")], [("i_a", LVec.lit "1x0z11")], [("i_a", LVec.lit "zzzxxx")]] ==
  .ok ["i_a=101011 o_y=010100", "i_a=010110 o_y=101001", "i_a=1x0z11 o_y=0x1x00", "i_a=zzzxxx o_y=xxxxxx"]
-- D refuses this row loudly
#guard refuses "Instance: module instance 'u0' of 'pea_port_child' outside the canonical E memory route"
  (coreRows ["i_a", "o_y"] (PDesign.instantiateCoreMem pea_port.pdesign []) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "010110")], [("i_a", LVec.lit "1x0z11")], [("i_a", LVec.lit "zzzxxx")]])

/-! `pea_param`: Xcelium gives i_a=101011 o_y=011101 o_z=110100 | i_a=1x0z11 o_y=z111x0 o_z=xxxxxx | i_a=111000 o_y=000111 o_z=000001; Icarus agrees. -/
#guard run2Rows ["i_a", "o_y", "o_z"] (pea_param.pdesign.instantiateD2 [(2 : Int), (3 : Int)]) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "1x0z11")], [("i_a", LVec.lit "111000")]] ==
  .ok ["i_a=101011 o_y=011101 o_z=110100", "i_a=1x0z11 o_y=z111x0 o_z=xxxxxx", "i_a=111000 o_y=000111 o_z=000001"]
-- mem2 refuses this row loudly
#guard refuses "memory target 'o_y' is not declared"
  (mem2Rows ["i_a", "o_y", "o_z"] (pea_param.pdesign.instantiateMemD2 [(2 : Int), (3 : Int)]) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "1x0z11")], [("i_a", LVec.lit "111000")]])
#guard coreRows ["i_a", "o_y", "o_z"] (PDesign.instantiateE2 pea_param.pdesign [(2 : Int), (3 : Int)]) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "1x0z11")], [("i_a", LVec.lit "111000")]] ==
  .ok ["i_a=101011 o_y=011101 o_z=110100", "i_a=1x0z11 o_y=z111x0 o_z=xxxxxx", "i_a=111000 o_y=000111 o_z=000001"]
#guard coreRows ["i_a", "o_y", "o_z"] (pea_param.e 2 3) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "1x0z11")], [("i_a", LVec.lit "111000")]] ==
  .ok ["i_a=101011 o_y=011101 o_z=110100", "i_a=1x0z11 o_y=z111x0 o_z=xxxxxx", "i_a=111000 o_y=000111 o_z=000001"]
#guard coreRows ["i_a", "o_y", "o_z"] (PDesign.instantiateCoreMem pea_param.pdesign [(2 : Int), (3 : Int)]) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "1x0z11")], [("i_a", LVec.lit "111000")]] ==
  .ok ["i_a=101011 o_y=011101 o_z=110100", "i_a=1x0z11 o_y=z111x0 o_z=xxxxxx", "i_a=111000 o_y=000111 o_z=000001"]

/-! `pea_param_n3w5` at N = 3, W = 5: Xcelium gives i_a=101011100111111 o_y=11111xxxxx10101 o_z=101101101000000 | i_a=1x0z1100110z011 o_y=0z011xxxxx1x0z1 o_z=xxxxx10100xxxxx | i_a=000001111100000 o_y=00000xxxxx00000 o_z=000010000000001; Icarus gives z for x here (declared in cases2.json). -/
#guard run2Rows ["i_a", "o_y", "o_z"] (pea_param.pdesign.instantiateD2 [(3 : Int), (5 : Int)]) [[("i_a", LVec.lit "101011100111111")], [("i_a", LVec.lit "1x0z1100110z011")], [("i_a", LVec.lit "000001111100000")]] ==
  .ok ["i_a=101011100111111 o_y=11111xxxxx10101 o_z=101101101000000", "i_a=1x0z1100110z011 o_y=0z011xxxxx1x0z1 o_z=xxxxx10100xxxxx", "i_a=000001111100000 o_y=00000xxxxx00000 o_z=000010000000001"]
-- mem2 refuses this row loudly
#guard refuses "memory target 'o_y' is not declared"
  (mem2Rows ["i_a", "o_y", "o_z"] (pea_param.pdesign.instantiateMemD2 [(3 : Int), (5 : Int)]) [[("i_a", LVec.lit "101011100111111")], [("i_a", LVec.lit "1x0z1100110z011")], [("i_a", LVec.lit "000001111100000")]])
#guard coreRows ["i_a", "o_y", "o_z"] (PDesign.instantiateE2 pea_param.pdesign [(3 : Int), (5 : Int)]) [[("i_a", LVec.lit "101011100111111")], [("i_a", LVec.lit "1x0z1100110z011")], [("i_a", LVec.lit "000001111100000")]] ==
  .ok ["i_a=101011100111111 o_y=11111xxxxx10101 o_z=101101101000000", "i_a=1x0z1100110z011 o_y=0z011xxxxx1x0z1 o_z=xxxxx10100xxxxx", "i_a=000001111100000 o_y=00000xxxxx00000 o_z=000010000000001"]
#guard coreRows ["i_a", "o_y", "o_z"] (pea_param.e 3 5) [[("i_a", LVec.lit "101011100111111")], [("i_a", LVec.lit "1x0z1100110z011")], [("i_a", LVec.lit "000001111100000")]] ==
  .ok ["i_a=101011100111111 o_y=11111xxxxx10101 o_z=101101101000000", "i_a=1x0z1100110z011 o_y=0z011xxxxx1x0z1 o_z=xxxxx10100xxxxx", "i_a=000001111100000 o_y=00000xxxxx00000 o_z=000010000000001"]
#guard coreRows ["i_a", "o_y", "o_z"] (PDesign.instantiateCoreMem pea_param.pdesign [(3 : Int), (5 : Int)]) [[("i_a", LVec.lit "101011100111111")], [("i_a", LVec.lit "1x0z1100110z011")], [("i_a", LVec.lit "000001111100000")]] ==
  .ok ["i_a=101011100111111 o_y=11111xxxxx10101 o_z=101101101000000", "i_a=1x0z1100110z011 o_y=0z011xxxxx1x0z1 o_z=xxxxx10100xxxxx", "i_a=000001111100000 o_y=00000xxxxx00000 o_z=000010000000001"]

/-! `pea_param_n4w2` at N = 4, W = 2: Xcelium gives i_a=10110011 o_y=11xxxx10 o_z=11000100 | i_a=1x0z1111 o_y=11xxxx1x o_z=xxxx0000 | i_a=00011011 o_y=11xxxx00 o_z=01101100; Icarus gives z for x here (declared in cases2.json). -/
#guard run2Rows ["i_a", "o_y", "o_z"] (pea_param.pdesign.instantiateD2 [(4 : Int), (2 : Int)]) [[("i_a", LVec.lit "10110011")], [("i_a", LVec.lit "1x0z1111")], [("i_a", LVec.lit "00011011")]] ==
  .ok ["i_a=10110011 o_y=11xxxx10 o_z=11000100", "i_a=1x0z1111 o_y=11xxxx1x o_z=xxxx0000", "i_a=00011011 o_y=11xxxx00 o_z=01101100"]
-- mem2 refuses this row loudly
#guard refuses "memory target 'o_y' is not declared"
  (mem2Rows ["i_a", "o_y", "o_z"] (pea_param.pdesign.instantiateMemD2 [(4 : Int), (2 : Int)]) [[("i_a", LVec.lit "10110011")], [("i_a", LVec.lit "1x0z1111")], [("i_a", LVec.lit "00011011")]])
#guard coreRows ["i_a", "o_y", "o_z"] (PDesign.instantiateE2 pea_param.pdesign [(4 : Int), (2 : Int)]) [[("i_a", LVec.lit "10110011")], [("i_a", LVec.lit "1x0z1111")], [("i_a", LVec.lit "00011011")]] ==
  .ok ["i_a=10110011 o_y=11xxxx10 o_z=11000100", "i_a=1x0z1111 o_y=11xxxx1x o_z=xxxx0000", "i_a=00011011 o_y=11xxxx00 o_z=01101100"]
#guard coreRows ["i_a", "o_y", "o_z"] (pea_param.e 4 2) [[("i_a", LVec.lit "10110011")], [("i_a", LVec.lit "1x0z1111")], [("i_a", LVec.lit "00011011")]] ==
  .ok ["i_a=10110011 o_y=11xxxx10 o_z=11000100", "i_a=1x0z1111 o_y=11xxxx1x o_z=xxxx0000", "i_a=00011011 o_y=11xxxx00 o_z=01101100"]
#guard coreRows ["i_a", "o_y", "o_z"] (PDesign.instantiateCoreMem pea_param.pdesign [(4 : Int), (2 : Int)]) [[("i_a", LVec.lit "10110011")], [("i_a", LVec.lit "1x0z1111")], [("i_a", LVec.lit "00011011")]] ==
  .ok ["i_a=10110011 o_y=11xxxx10 o_z=11000100", "i_a=1x0z1111 o_y=11xxxx1x o_z=xxxx0000", "i_a=00011011 o_y=11xxxx00 o_z=01101100"]

/-! `pea_param_nz`: Xcelium gives i_a=101011 o_d=101011 o_a=011101 | i_a=1x0z11 o_d=1x0z11 o_a=z111x0; Icarus agrees. -/
#guard run2Rows ["i_a", "o_d", "o_a"] (pea_param_nz.pdesign.instantiateD2 [(3 : Int), (3 : Int)]) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "1x0z11")]] ==
  .ok ["i_a=101011 o_d=101011 o_a=011101", "i_a=1x0z11 o_d=1x0z11 o_a=z111x0"]
-- mem2 refuses this row loudly
#guard refuses "memory target 'o_d' is not declared"
  (mem2Rows ["i_a", "o_d", "o_a"] (pea_param_nz.pdesign.instantiateMemD2 [(3 : Int), (3 : Int)]) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "1x0z11")]])
#guard coreRows ["i_a", "o_d", "o_a"] (PDesign.instantiateE2 pea_param_nz.pdesign [(3 : Int), (3 : Int)]) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "1x0z11")]] ==
  .ok ["i_a=101011 o_d=101011 o_a=011101", "i_a=1x0z11 o_d=1x0z11 o_a=z111x0"]
#guard coreRows ["i_a", "o_d", "o_a"] (pea_param_nz.e 3 3) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "1x0z11")]] ==
  .ok ["i_a=101011 o_d=101011 o_a=011101", "i_a=1x0z11 o_d=1x0z11 o_a=z111x0"]
#guard coreRows ["i_a", "o_d", "o_a"] (PDesign.instantiateCoreMem pea_param_nz.pdesign [(3 : Int), (3 : Int)]) [[("i_a", LVec.lit "101011")], [("i_a", LVec.lit "1x0z11")]] ==
  .ok ["i_a=101011 o_d=101011 o_a=011101", "i_a=1x0z11 o_d=1x0z11 o_a=z111x0"]

/-! `pea_param_nz_lo5w2` at LO = 5, W = 2: Xcelium gives i_a=1011 o_d=1011 o_a=1110 | i_a=x1z0 o_d=x1z0 o_a=z0x1; Icarus agrees. -/
#guard run2Rows ["i_a", "o_d", "o_a"] (pea_param_nz.pdesign.instantiateD2 [(5 : Int), (2 : Int)]) [[("i_a", LVec.lit "1011")], [("i_a", LVec.lit "x1z0")]] ==
  .ok ["i_a=1011 o_d=1011 o_a=1110", "i_a=x1z0 o_d=x1z0 o_a=z0x1"]
-- mem2 refuses this row loudly
#guard refuses "memory target 'o_d' is not declared"
  (mem2Rows ["i_a", "o_d", "o_a"] (pea_param_nz.pdesign.instantiateMemD2 [(5 : Int), (2 : Int)]) [[("i_a", LVec.lit "1011")], [("i_a", LVec.lit "x1z0")]])
#guard coreRows ["i_a", "o_d", "o_a"] (PDesign.instantiateE2 pea_param_nz.pdesign [(5 : Int), (2 : Int)]) [[("i_a", LVec.lit "1011")], [("i_a", LVec.lit "x1z0")]] ==
  .ok ["i_a=1011 o_d=1011 o_a=1110", "i_a=x1z0 o_d=x1z0 o_a=z0x1"]
#guard coreRows ["i_a", "o_d", "o_a"] (pea_param_nz.e 5 2) [[("i_a", LVec.lit "1011")], [("i_a", LVec.lit "x1z0")]] ==
  .ok ["i_a=1011 o_d=1011 o_a=1110", "i_a=x1z0 o_d=x1z0 o_a=z0x1"]
#guard coreRows ["i_a", "o_d", "o_a"] (PDesign.instantiateCoreMem pea_param_nz.pdesign [(5 : Int), (2 : Int)]) [[("i_a", LVec.lit "1011")], [("i_a", LVec.lit "x1z0")]] ==
  .ok ["i_a=1011 o_d=1011 o_a=1110", "i_a=x1z0 o_d=x1z0 o_a=z0x1"]

/-! `pea_param_nz_lo0w4` at LO = 0, W = 4: Xcelium gives i_a=10110110 o_d=10110110 o_a=01101011 | i_a=1x0z0011 o_d=1x0z0011 o_a=00111x0z; Icarus agrees. -/
#guard run2Rows ["i_a", "o_d", "o_a"] (pea_param_nz.pdesign.instantiateD2 [(0 : Int), (4 : Int)]) [[("i_a", LVec.lit "10110110")], [("i_a", LVec.lit "1x0z0011")]] ==
  .ok ["i_a=10110110 o_d=10110110 o_a=01101011", "i_a=1x0z0011 o_d=1x0z0011 o_a=00111x0z"]
-- mem2 refuses this row loudly
#guard refuses "memory target 'o_d' is not declared"
  (mem2Rows ["i_a", "o_d", "o_a"] (pea_param_nz.pdesign.instantiateMemD2 [(0 : Int), (4 : Int)]) [[("i_a", LVec.lit "10110110")], [("i_a", LVec.lit "1x0z0011")]])
#guard coreRows ["i_a", "o_d", "o_a"] (PDesign.instantiateE2 pea_param_nz.pdesign [(0 : Int), (4 : Int)]) [[("i_a", LVec.lit "10110110")], [("i_a", LVec.lit "1x0z0011")]] ==
  .ok ["i_a=10110110 o_d=10110110 o_a=01101011", "i_a=1x0z0011 o_d=1x0z0011 o_a=00111x0z"]
#guard coreRows ["i_a", "o_d", "o_a"] (pea_param_nz.e 0 4) [[("i_a", LVec.lit "10110110")], [("i_a", LVec.lit "1x0z0011")]] ==
  .ok ["i_a=10110110 o_d=10110110 o_a=01101011", "i_a=1x0z0011 o_d=1x0z0011 o_a=00111x0z"]
#guard coreRows ["i_a", "o_d", "o_a"] (PDesign.instantiateCoreMem pea_param_nz.pdesign [(0 : Int), (4 : Int)]) [[("i_a", LVec.lit "10110110")], [("i_a", LVec.lit "1x0z0011")]] ==
  .ok ["i_a=10110110 o_d=10110110 o_a=01101011", "i_a=1x0z0011 o_d=1x0z0011 o_a=00111x0z"]

/-! `pea_oor_bits`: Xcelium gives a=1011 v=1xxxxxx1 | a=0110 v=0xxxxxx0 | a=x1z0 v=xxxxxxx0; Icarus rejects the source. -/
#guard run2Rows ["a", "v"] (pea_oor_bits.pdesign.instantiateD2 []) [[("a", LVec.lit "1011")], [("a", LVec.lit "0110")], [("a", LVec.lit "x1z0")]] ==
  .ok ["a=1011 v=1xxxxxx1", "a=0110 v=0xxxxxx0", "a=x1z0 v=xxxxxxx0"]
#guard mem2Rows ["a", "v"] (pea_oor_bits.pdesign.instantiateMemD2 []) [[("a", LVec.lit "1011")], [("a", LVec.lit "0110")], [("a", LVec.lit "x1z0")]] ==
  .ok ["a=1011 v=1xxxxxx1", "a=0110 v=0xxxxxx0", "a=x1z0 v=xxxxxxx0"]
#guard coreRows ["a", "v"] (PDesign.instantiateE2 pea_oor_bits.pdesign []) [[("a", LVec.lit "1011")], [("a", LVec.lit "0110")], [("a", LVec.lit "x1z0")]] ==
  .ok ["a=1011 v=1xxxxxx1", "a=0110 v=0xxxxxx0", "a=x1z0 v=xxxxxxx0"]
#guard coreRows ["a", "v"] (pea_oor_bits.e) [[("a", LVec.lit "1011")], [("a", LVec.lit "0110")], [("a", LVec.lit "x1z0")]] ==
  .ok ["a=1011 v=1xxxxxx1", "a=0110 v=0xxxxxx0", "a=x1z0 v=xxxxxxx0"]
#guard coreRows ["a", "v"] (PDesign.instantiateCoreMem pea_oor_bits.pdesign []) [[("a", LVec.lit "1011")], [("a", LVec.lit "0110")], [("a", LVec.lit "x1z0")]] ==
  .ok ["a=1011 v=1xxxxxx1", "a=0110 v=0xxxxxx0", "a=x1z0 v=xxxxxxx0"]

/-! `pea_oor_param`: Xcelium gives a=1011 b=101 p=xxx1 q=1xxx e=xxx101 f=xxx101 | a=0110 b=0x1 p=xxx0 q=0xxx e=xxx0x1 f=xxx0x1 | a=x1z0 b=z10 p=xxx0 q=xxxx e=xxxz10 f=xxxz10; Icarus rejects the source. -/
#guard run2Rows ["a", "b", "p", "q", "e", "f"] (pea_oor_param.pdesign.instantiateD2 [(2 : Int)]) [[("a", LVec.lit "1011"), ("b", LVec.lit "101")], [("a", LVec.lit "0110"), ("b", LVec.lit "0x1")], [("a", LVec.lit "x1z0"), ("b", LVec.lit "z10")]] ==
  .ok ["a=1011 b=101 p=xxx1 q=1xxx e=xxx101 f=xxx101", "a=0110 b=0x1 p=xxx0 q=0xxx e=xxx0x1 f=xxx0x1", "a=x1z0 b=z10 p=xxx0 q=xxxx e=xxxz10 f=xxxz10"]
-- mem2 refuses this row loudly
#guard refuses "memory target 'p' is not declared"
  (mem2Rows ["a", "b", "p", "q", "e", "f"] (pea_oor_param.pdesign.instantiateMemD2 [(2 : Int)]) [[("a", LVec.lit "1011"), ("b", LVec.lit "101")], [("a", LVec.lit "0110"), ("b", LVec.lit "0x1")], [("a", LVec.lit "x1z0"), ("b", LVec.lit "z10")]])
#guard coreRows ["a", "b", "p", "q", "e", "f"] (PDesign.instantiateE2 pea_oor_param.pdesign [(2 : Int)]) [[("a", LVec.lit "1011"), ("b", LVec.lit "101")], [("a", LVec.lit "0110"), ("b", LVec.lit "0x1")], [("a", LVec.lit "x1z0"), ("b", LVec.lit "z10")]] ==
  .ok ["a=1011 b=101 p=xxx1 q=1xxx e=xxx101 f=xxx101", "a=0110 b=0x1 p=xxx0 q=0xxx e=xxx0x1 f=xxx0x1", "a=x1z0 b=z10 p=xxx0 q=xxxx e=xxxz10 f=xxxz10"]
#guard coreRows ["a", "b", "p", "q", "e", "f"] (pea_oor_param.e 2) [[("a", LVec.lit "1011"), ("b", LVec.lit "101")], [("a", LVec.lit "0110"), ("b", LVec.lit "0x1")], [("a", LVec.lit "x1z0"), ("b", LVec.lit "z10")]] ==
  .ok ["a=1011 b=101 p=xxx1 q=1xxx e=xxx101 f=xxx101", "a=0110 b=0x1 p=xxx0 q=0xxx e=xxx0x1 f=xxx0x1", "a=x1z0 b=z10 p=xxx0 q=xxxx e=xxxz10 f=xxxz10"]
#guard coreRows ["a", "b", "p", "q", "e", "f"] (PDesign.instantiateCoreMem pea_oor_param.pdesign [(2 : Int)]) [[("a", LVec.lit "1011"), ("b", LVec.lit "101")], [("a", LVec.lit "0110"), ("b", LVec.lit "0x1")], [("a", LVec.lit "x1z0"), ("b", LVec.lit "z10")]] ==
  .ok ["a=1011 b=101 p=xxx1 q=1xxx e=xxx101 f=xxx101", "a=0110 b=0x1 p=xxx0 q=0xxx e=xxx0x1 f=xxx0x1", "a=x1z0 b=z10 p=xxx0 q=xxxx e=xxxz10 f=xxxz10"]

/-! `pea_oor_param_lo0` at LO = 0: Xcelium gives a=1011 b=101 p=xxx1 q=1xxx e=xxx101 f=xxx101 | a=0110 b=0x1 p=xxx0 q=0xxx e=xxx0x1 f=xxx0x1 | a=x1z0 b=z10 p=xxx0 q=xxxx e=xxxz10 f=xxxz10; Icarus rejects the source. -/
#guard run2Rows ["a", "b", "p", "q", "e", "f"] (pea_oor_param.pdesign.instantiateD2 [(0 : Int)]) [[("a", LVec.lit "1011"), ("b", LVec.lit "101")], [("a", LVec.lit "0110"), ("b", LVec.lit "0x1")], [("a", LVec.lit "x1z0"), ("b", LVec.lit "z10")]] ==
  .ok ["a=1011 b=101 p=xxx1 q=1xxx e=xxx101 f=xxx101", "a=0110 b=0x1 p=xxx0 q=0xxx e=xxx0x1 f=xxx0x1", "a=x1z0 b=z10 p=xxx0 q=xxxx e=xxxz10 f=xxxz10"]
-- mem2 refuses this row loudly
#guard refuses "memory target 'p' is not declared"
  (mem2Rows ["a", "b", "p", "q", "e", "f"] (pea_oor_param.pdesign.instantiateMemD2 [(0 : Int)]) [[("a", LVec.lit "1011"), ("b", LVec.lit "101")], [("a", LVec.lit "0110"), ("b", LVec.lit "0x1")], [("a", LVec.lit "x1z0"), ("b", LVec.lit "z10")]])
#guard coreRows ["a", "b", "p", "q", "e", "f"] (PDesign.instantiateE2 pea_oor_param.pdesign [(0 : Int)]) [[("a", LVec.lit "1011"), ("b", LVec.lit "101")], [("a", LVec.lit "0110"), ("b", LVec.lit "0x1")], [("a", LVec.lit "x1z0"), ("b", LVec.lit "z10")]] ==
  .ok ["a=1011 b=101 p=xxx1 q=1xxx e=xxx101 f=xxx101", "a=0110 b=0x1 p=xxx0 q=0xxx e=xxx0x1 f=xxx0x1", "a=x1z0 b=z10 p=xxx0 q=xxxx e=xxxz10 f=xxxz10"]
#guard coreRows ["a", "b", "p", "q", "e", "f"] (pea_oor_param.e 0) [[("a", LVec.lit "1011"), ("b", LVec.lit "101")], [("a", LVec.lit "0110"), ("b", LVec.lit "0x1")], [("a", LVec.lit "x1z0"), ("b", LVec.lit "z10")]] ==
  .ok ["a=1011 b=101 p=xxx1 q=1xxx e=xxx101 f=xxx101", "a=0110 b=0x1 p=xxx0 q=0xxx e=xxx0x1 f=xxx0x1", "a=x1z0 b=z10 p=xxx0 q=xxxx e=xxxz10 f=xxxz10"]
#guard coreRows ["a", "b", "p", "q", "e", "f"] (PDesign.instantiateCoreMem pea_oor_param.pdesign [(0 : Int)]) [[("a", LVec.lit "1011"), ("b", LVec.lit "101")], [("a", LVec.lit "0110"), ("b", LVec.lit "0x1")], [("a", LVec.lit "x1z0"), ("b", LVec.lit "z10")]] ==
  .ok ["a=1011 b=101 p=xxx1 q=1xxx e=xxx101 f=xxx101", "a=0110 b=0x1 p=xxx0 q=0xxx e=xxx0x1 f=xxx0x1", "a=x1z0 b=z10 p=xxx0 q=xxxx e=xxxz10 f=xxxz10"]

/-! `pea_oor_param_lo5` at LO = 5: Xcelium gives a=1011 b=101 p=xxx1 q=1xxx e=xxx101 f=xxx101 | a=0110 b=0x1 p=xxx0 q=0xxx e=xxx0x1 f=xxx0x1 | a=x1z0 b=z10 p=xxx0 q=xxxx e=xxxz10 f=xxxz10; Icarus rejects the source. -/
#guard run2Rows ["a", "b", "p", "q", "e", "f"] (pea_oor_param.pdesign.instantiateD2 [(5 : Int)]) [[("a", LVec.lit "1011"), ("b", LVec.lit "101")], [("a", LVec.lit "0110"), ("b", LVec.lit "0x1")], [("a", LVec.lit "x1z0"), ("b", LVec.lit "z10")]] ==
  .ok ["a=1011 b=101 p=xxx1 q=1xxx e=xxx101 f=xxx101", "a=0110 b=0x1 p=xxx0 q=0xxx e=xxx0x1 f=xxx0x1", "a=x1z0 b=z10 p=xxx0 q=xxxx e=xxxz10 f=xxxz10"]
-- mem2 refuses this row loudly
#guard refuses "memory target 'p' is not declared"
  (mem2Rows ["a", "b", "p", "q", "e", "f"] (pea_oor_param.pdesign.instantiateMemD2 [(5 : Int)]) [[("a", LVec.lit "1011"), ("b", LVec.lit "101")], [("a", LVec.lit "0110"), ("b", LVec.lit "0x1")], [("a", LVec.lit "x1z0"), ("b", LVec.lit "z10")]])
#guard coreRows ["a", "b", "p", "q", "e", "f"] (PDesign.instantiateE2 pea_oor_param.pdesign [(5 : Int)]) [[("a", LVec.lit "1011"), ("b", LVec.lit "101")], [("a", LVec.lit "0110"), ("b", LVec.lit "0x1")], [("a", LVec.lit "x1z0"), ("b", LVec.lit "z10")]] ==
  .ok ["a=1011 b=101 p=xxx1 q=1xxx e=xxx101 f=xxx101", "a=0110 b=0x1 p=xxx0 q=0xxx e=xxx0x1 f=xxx0x1", "a=x1z0 b=z10 p=xxx0 q=xxxx e=xxxz10 f=xxxz10"]
#guard coreRows ["a", "b", "p", "q", "e", "f"] (pea_oor_param.e 5) [[("a", LVec.lit "1011"), ("b", LVec.lit "101")], [("a", LVec.lit "0110"), ("b", LVec.lit "0x1")], [("a", LVec.lit "x1z0"), ("b", LVec.lit "z10")]] ==
  .ok ["a=1011 b=101 p=xxx1 q=1xxx e=xxx101 f=xxx101", "a=0110 b=0x1 p=xxx0 q=0xxx e=xxx0x1 f=xxx0x1", "a=x1z0 b=z10 p=xxx0 q=xxxx e=xxxz10 f=xxxz10"]
#guard coreRows ["a", "b", "p", "q", "e", "f"] (PDesign.instantiateCoreMem pea_oor_param.pdesign [(5 : Int)]) [[("a", LVec.lit "1011"), ("b", LVec.lit "101")], [("a", LVec.lit "0110"), ("b", LVec.lit "0x1")], [("a", LVec.lit "x1z0"), ("b", LVec.lit "z10")]] ==
  .ok ["a=1011 b=101 p=xxx1 q=1xxx e=xxx101 f=xxx101", "a=0110 b=0x1 p=xxx0 q=0xxx e=xxx0x1 f=xxx0x1", "a=x1z0 b=z10 p=xxx0 q=xxxx e=xxxz10 f=xxxz10"]

/-! `pea_oor_lit`: Xcelium gives a=1011 u=1xxxxxxx w=xxx0 | a=x1z0 u=0xxxxxxx w=xxx1; Icarus rejects the source. -/
-- run2 refuses this row loudly
#guard refuses "unsupported process 'AssignmentExpression:target'"
  (run2Rows ["a", "u", "w"] (pea_oor_lit.pdesign.instantiateD2 []) [[("a", LVec.lit "1011")], [("a", LVec.lit "x1z0")]])
-- mem2 refuses this row loudly
#guard refuses "AssignmentExpression:target: u[8] = a[1]"
  (mem2Rows ["a", "u", "w"] (pea_oor_lit.pdesign.instantiateMemD2 []) [[("a", LVec.lit "1011")], [("a", LVec.lit "x1z0")]])
-- E refuses this row loudly
#guard refuses "AssignmentExpression:target: u[8] = a[1]"
  (coreRows ["a", "u", "w"] (PDesign.instantiateE2 pea_oor_lit.pdesign []) [[("a", LVec.lit "1011")], [("a", LVec.lit "x1z0")]])
-- X.e refuses this row loudly
#guard refuses "AssignmentExpression:target: u[8] = a[1]"
  (coreRows ["a", "u", "w"] (pea_oor_lit.e) [[("a", LVec.lit "1011")], [("a", LVec.lit "x1z0")]])
-- D refuses this row loudly
#guard refuses "AssignmentExpression:target: u[8] = a[1]"
  (coreRows ["a", "u", "w"] (PDesign.instantiateCoreMem pea_oor_lit.pdesign []) [[("a", LVec.lit "1011")], [("a", LVec.lit "x1z0")]])

/-! `pea_oor_comb`: Xcelium gives a=1011 v=10111010 r=100011 | a=0110 v=01100111 r=001110 | a=x1z0 v=x1z0x1z1 r=0x11z0; Icarus rejects the source. -/
#guard run2Rows ["a", "v", "r"] (pea_oor_comb.pdesign.instantiateD2 []) [[("a", LVec.lit "1011")], [("a", LVec.lit "0110")], [("a", LVec.lit "x1z0")]] ==
  .ok ["a=1011 v=10111010 r=100011", "a=0110 v=01100111 r=001110", "a=x1z0 v=x1z0x1z1 r=0x11z0"]
#guard mem2Rows ["a", "v", "r"] (pea_oor_comb.pdesign.instantiateMemD2 []) [[("a", LVec.lit "1011")], [("a", LVec.lit "0110")], [("a", LVec.lit "x1z0")]] ==
  .ok ["a=1011 v=10111010 r=100011", "a=0110 v=01100111 r=001110", "a=x1z0 v=x1z0x1z1 r=0x11z0"]
#guard coreRows ["a", "v", "r"] (PDesign.instantiateE2 pea_oor_comb.pdesign []) [[("a", LVec.lit "1011")], [("a", LVec.lit "0110")], [("a", LVec.lit "x1z0")]] ==
  .ok ["a=1011 v=10111010 r=100011", "a=0110 v=01100111 r=001110", "a=x1z0 v=x1z0x1z1 r=0x11z0"]
#guard coreRows ["a", "v", "r"] (pea_oor_comb.e) [[("a", LVec.lit "1011")], [("a", LVec.lit "0110")], [("a", LVec.lit "x1z0")]] ==
  .ok ["a=1011 v=10111010 r=100011", "a=0110 v=01100111 r=001110", "a=x1z0 v=x1z0x1z1 r=0x11z0"]
#guard coreRows ["a", "v", "r"] (PDesign.instantiateCoreMem pea_oor_comb.pdesign []) [[("a", LVec.lit "1011")], [("a", LVec.lit "0110")], [("a", LVec.lit "x1z0")]] ==
  .ok ["a=1011 v=10111010 r=100011", "a=0110 v=01100111 r=001110", "a=x1z0 v=x1z0x1z1 r=0x11z0"]

/-! `pea_oor_ff`: Xcelium gives d=1011 q=10111011 s=011100 | d=0110 q=01100110 s=110001 | d=x1z0 q=x1z0x1z0 s=1z00x1; Icarus rejects the source. -/
#guard run2Rows ["d", "q", "s"] (pea_oor_ff.pdesign.instantiateD2 []) [[("d", LVec.lit "1011")], [("d", LVec.lit "0110")], [("d", LVec.lit "x1z0")]] ==
  .ok ["d=1011 q=10111011 s=011100", "d=0110 q=01100110 s=110001", "d=x1z0 q=x1z0x1z0 s=1z00x1"]
#guard mem2RowsClk "clk" ["d", "q", "s"] (pea_oor_ff.pdesign.instantiateMemD2 []) [[("d", LVec.lit "1011")], [("d", LVec.lit "0110")], [("d", LVec.lit "x1z0")]] ==
  .ok ["d=1011 q=10111011 s=011100", "d=0110 q=01100110 s=110001", "d=x1z0 q=x1z0x1z0 s=1z00x1"]
#guard coreRowsClk "clk" ["d", "q", "s"] (PDesign.instantiateE2 pea_oor_ff.pdesign []) [[("d", LVec.lit "1011")], [("d", LVec.lit "0110")], [("d", LVec.lit "x1z0")]] ==
  .ok ["d=1011 q=10111011 s=011100", "d=0110 q=01100110 s=110001", "d=x1z0 q=x1z0x1z0 s=1z00x1"]
#guard coreRowsClk "clk" ["d", "q", "s"] (pea_oor_ff.e) [[("d", LVec.lit "1011")], [("d", LVec.lit "0110")], [("d", LVec.lit "x1z0")]] ==
  .ok ["d=1011 q=10111011 s=011100", "d=0110 q=01100110 s=110001", "d=x1z0 q=x1z0x1z0 s=1z00x1"]
#guard coreRowsClk "clk" ["d", "q", "s"] (PDesign.instantiateCoreMem pea_oor_ff.pdesign []) [[("d", LVec.lit "1011")], [("d", LVec.lit "0110")], [("d", LVec.lit "x1z0")]] ==
  .ok ["d=1011 q=10111011 s=011100", "d=0110 q=01100110 s=110001", "d=x1z0 q=x1z0x1z0 s=1z00x1"]

/-! `pea_oor_read`: Xcelium gives v=10110011 y=101011 p=1011 o1=x o2=xxx o3=x o4=xxxxx | v=1x0z0011 y=1x0z11 p=x1z0 o1=x o2=xxx o3=x o4=xxxxx; Icarus rejects the source. -/
#guard run2Rows ["v", "y", "p", "o1", "o2", "o3", "o4"] (pea_oor_read.pdesign.instantiateD2 [(2 : Int)]) [[("v", LVec.lit "10110011"), ("y", LVec.lit "101011"), ("p", LVec.lit "1011")], [("v", LVec.lit "1x0z0011"), ("y", LVec.lit "1x0z11"), ("p", LVec.lit "x1z0")]] ==
  .ok ["v=10110011 y=101011 p=1011 o1=x o2=xxx o3=x o4=xxxxx", "v=1x0z0011 y=1x0z11 p=x1z0 o1=x o2=xxx o3=x o4=xxxxx"]
-- mem2 refuses this row loudly
#guard refuses "memory RHS 'p' is not declared"
  (mem2Rows ["v", "y", "p", "o1", "o2", "o3", "o4"] (pea_oor_read.pdesign.instantiateMemD2 [(2 : Int)]) [[("v", LVec.lit "10110011"), ("y", LVec.lit "101011"), ("p", LVec.lit "1011")], [("v", LVec.lit "1x0z0011"), ("y", LVec.lit "1x0z11"), ("p", LVec.lit "x1z0")]])
#guard coreRows ["v", "y", "p", "o1", "o2", "o3", "o4"] (PDesign.instantiateE2 pea_oor_read.pdesign [(2 : Int)]) [[("v", LVec.lit "10110011"), ("y", LVec.lit "101011"), ("p", LVec.lit "1011")], [("v", LVec.lit "1x0z0011"), ("y", LVec.lit "1x0z11"), ("p", LVec.lit "x1z0")]] ==
  .ok ["v=10110011 y=101011 p=1011 o1=x o2=xxx o3=x o4=xxxxx", "v=1x0z0011 y=1x0z11 p=x1z0 o1=x o2=xxx o3=x o4=xxxxx"]
#guard coreRows ["v", "y", "p", "o1", "o2", "o3", "o4"] (pea_oor_read.e 2) [[("v", LVec.lit "10110011"), ("y", LVec.lit "101011"), ("p", LVec.lit "1011")], [("v", LVec.lit "1x0z0011"), ("y", LVec.lit "1x0z11"), ("p", LVec.lit "x1z0")]] ==
  .ok ["v=10110011 y=101011 p=1011 o1=x o2=xxx o3=x o4=xxxxx", "v=1x0z0011 y=1x0z11 p=x1z0 o1=x o2=xxx o3=x o4=xxxxx"]
#guard coreRows ["v", "y", "p", "o1", "o2", "o3", "o4"] (PDesign.instantiateCoreMem pea_oor_read.pdesign [(2 : Int)]) [[("v", LVec.lit "10110011"), ("y", LVec.lit "101011"), ("p", LVec.lit "1011")], [("v", LVec.lit "1x0z0011"), ("y", LVec.lit "1x0z11"), ("p", LVec.lit "x1z0")]] ==
  .ok ["v=10110011 y=101011 p=1011 o1=x o2=xxx o3=x o4=xxxxx", "v=1x0z0011 y=1x0z11 p=x1z0 o1=x o2=xxx o3=x o4=xxxxx"]

/-! `pea_oor_read_neg`: Xcelium gives v=10110011 o1=x o2=x1 | v=1x0z0011 o1=x o2=x1; Icarus agrees. -/
-- run2 refuses this row loudly
#guard refuses "unsupported expression 'BitSel:index'"
  (run2Rows ["v", "o1", "o2"] (pea_oor_read_neg.pdesign.instantiateD2 []) [[("v", LVec.lit "10110011")], [("v", LVec.lit "1x0z0011")]])
-- mem2 refuses this row loudly
#guard refuses "unsupported expression 'BitSel:index'"
  (mem2Rows ["v", "o1", "o2"] (pea_oor_read_neg.pdesign.instantiateMemD2 []) [[("v", LVec.lit "10110011")], [("v", LVec.lit "1x0z0011")]])
-- E refuses this row loudly
#guard refuses "unsupported expression 'BitSel:index'"
  (coreRows ["v", "o1", "o2"] (PDesign.instantiateE2 pea_oor_read_neg.pdesign []) [[("v", LVec.lit "10110011")], [("v", LVec.lit "1x0z0011")]])
-- X.e refuses this row loudly
#guard refuses "unsupported expression 'BitSel:index'"
  (coreRows ["v", "o1", "o2"] (pea_oor_read_neg.e) [[("v", LVec.lit "10110011")], [("v", LVec.lit "1x0z0011")]])
-- D refuses this row loudly
#guard refuses "unsupported expression 'BitSel:index'"
  (coreRows ["v", "o1", "o2"] (PDesign.instantiateCoreMem pea_oor_read_neg.pdesign []) [[("v", LVec.lit "10110011")], [("v", LVec.lit "1x0z0011")]])

/-! The two retained pre-fix settle passes, `settleAssignAtBeforeArrayBitSel` and
`settleAssignAtV0` (both verbatim), reproduce the reported wrong value on `pea_2d` at
`i_a = 101011`; the settle pass the routes run gives the simulators' value.  This is the
counterexample to the previous statement of `settleAssignAt_eq_beforeArrayBitSel` (`pea_2d` has
no arrayBitSel target). -/
def settleThree : Option (String × String × String) :=
  match pea_2d.e with
  | .ok E =>
      match E.initialState with
      | .ok s0 =>
          let s1 := E.setScalarState s0 "i_a" (LVec.lit "101011")
          let view := E.scalar.view s1.scalar
          match E.settleAssignAtBeforeArrayBitSel E.env E.elems s1 view 0 E.processes.toList,
              E.settleAssignAtV0 E.env E.elems s1 view 0 E.processes.toList,
              E.settleAssignAt E.env E.elems s1 view 0 E.processes.toList with
          | .ok (_, before), .ok (_, old), .ok (_, new) =>
              some (SvState.showSignal before "o_y", SvState.showSignal old "o_y",
                SvState.showSignal new "o_y")
          | _, _, _ => none
      | _ => none
  | _ => none

#guard settleThree == some ("xx1011", "xx1011", "101011")

end Examples.«system-verilog».sem2.packed_element_assign_e
