# Continuous assignments to elements of packed arrays

`assign o_y[0] = i_a[0]; assign o_y[1] = i_a[1];` on `logic [1:0][2:0]` with
`i_a = 6'b101_011` gives `o_y = 6'b101_011` in every simulator. Until
2026-12-01 canonical E, `X.e` and `PDesign.instantiateCoreMem` gave
`6'bxx1_011`: the continuous-assignment element write
(`CoreMemDesign.writeScalarBitAssign`) wrote the right-hand side, evaluated at
context width 1, at bit `index` and bounds-checked the whole vector, instead
of writing the element's window (IEEE 1800-2023 §7.4.5: offset
`index * element width`, width the element width) with the right-hand side
evaluated at the element width (§10.3.2, §11.6.1, §11.8.2). run2 and the
memory route were right. The write now goes through `instLhs2`, the target
lowering every route and canonical E's own procedural writes use; the old
helper `CoreMemDesign.writeScalarBitAssign` is unchanged (no longer called by
`settleAssignAt`), and the old settle pass is retained as
`CoreMemDesign.settleAssignAtV0`.

A write through a constant label outside the declared range has no effect
(§11.5.1). Past the end, every route already wrote nothing. A negative constant
`BitSel` label was refused by `instLhs2` on every route ("negative constant
index"); it now lowers to the zero-width window, the no-op `instLhs2` already
used for an out-of-range `ArraySel` label, so run2, the memory route, canonical
E (continuous, blocking and nonblocking writes), `X.e` and
`instantiateCoreMem` give the simulators' value. The old lowering is retained
as `instLhsLeaf2V0`/`instLhs2V0`; `instLhs2_of_V0` (every target lowered before
lowers the same) and `instLhs2_eq_V0_or_neg` (the negative label is the only
other change) are the conservativity theorems.

Rows (one module per file; `harness/sv/cases2.json` rows of the same names):

| Row | What |
| --- | --- |
| `pea_2d` | every element of `[1:0][2:0]` assigned (the reported shape); x and z in the data |
| `pea_3d` | single-index element selects of `[1:0][1:0][2:0]` (six-bit elements) |
| `pea_3d_cell` | two-index element selects of a three-dimensional array: run2 matches; canonical E, `X.e`, `instantiateCoreMem` and the memory route still refuse this target loudly, as before |
| `pea_ranges` | ascending `[0:1]`, non-zero-based `[3:2]` and ascending non-zero-based `[5:6]` dimensions |
| `pea_bits` | element width 1: bit-selects of `[7:0]`, `[7:4]` and `[0:3]` vectors, some bits unassigned (unchanged by the fix) |
| `pea_add` | context-determined right-hand sides `a + b` and `(a + b) >> 1` into 3-bit elements (the carry is dropped) and 4-bit elements (the carry is kept) |
| `pea_partial` | only some elements of a variable assigned: the others stay x (§6.8) |
| `pea_partial_net` | one element of an output net driven: the simulators give z elsewhere; every route refuses the net (`PortSymbol:net-z`), as before |
| `pea_oob` | a constant label outside the range: the write has no effect (§11.5.1) |
| `pea_xidx` | x and z labels: the writes have no effect (§11.5.1); the loader and run2 refuse the design at their driver check (`PortConn:driver`) |
| `pea_neg`, `pea_neg1` | a negative constant label, on `[1:0][2:0]` and on a one-dimensional `[7:0]` (element width 1): the write has no effect on every route; before 2026-12-01 run2 and the memory route refused it (`negative constant index`) and canonical E wrote nothing |
| `pea_oor_bits` | negative (`v[-1]`) and past-the-end (`v[8]`) constant labels of a one-dimensional `[7:0]` (element width 1) |
| `pea_oor_param` (`LO=2`), `pea_oor_param_lo0`, `pea_oor_param_lo5` | labels `LO-1` and past the end of parameter-based descending `[LO+3:LO]` and ascending `[LO:LO+3]` vectors and of `[LO+1:LO][2:0]` and `[LO:LO+1][2:0]` arrays (element widths 1 and 3; raw `ArraySel` labels); at `LO=0` the label `LO-1` is negative. The memory route refuses an `ArraySel` target on scalar storage (`memory target 'p' is not declared`), as before. The two override rows are pinned here only, not in `cases2.json`: its unavailable-oracle unit tests run every `icarus_unavailable` row hermetically, and a row with parameter overrides makes `diff_test2.py`'s multi-point cross-check launch the extractor |
| `pea_oor_lit` | out-of-range literal labels of an ascending `[0:7]` and a non-zero-based `[7:4]` vector: the extractor refuses these two targets (`AssignmentExpression:target`), so every route refuses the design loudly, as before |
| `pea_oor_comb`, `pea_oor_ff` | negative and past-the-end constant labels in `always_comb` blocking writes and `always_ff` nonblocking writes, on `[7:0]` and `[1:0][2:0]`: no effect on every route; before 2026-12-01 every route refused the negative ones |
| `pea_oor_read` | reads through past-the-end constant labels (`v[8]`, `y[2]` on `[1:0][2:0]`, `p[LO+4]`) give x on every route (§11.5.1), unchanged; the memory route refuses the `ArraySel` read of `p`, as before |
| `pea_oor_read_neg` | a read through a negative constant label (`v[-1]`): the simulators give x; every route refuses it loudly (`BitSel:index`, negative constant index), unchanged by this fix |
| `pea_xlabel` | an x label of an element of a parameter-based `[LO+1:LO]` range (a raw `ArraySel` label): the simulators write nothing; run2, canonical E, `X.e` and `instantiateCoreMem` refuse it loudly (`x/z literal in a constant context`); before the fix canonical E wrote the `o_d[LO]` element at bit `LO` |
| `pea_port` | output ports of two instances connected to `o_y[0]` and `o_y[1]` (§23.3.3: a port connection is a continuous assignment); canonical E and `X.e` run `instantiateE2H`, which flattens the hierarchy into continuous element writes and instantiates the merged design with `instantiateCoreMem`; `instantiateCoreMem` on the unflattened top and the memory route refuse the instances, as before |
| `pea_param` (`N=2, W=3`), `pea_param_n3w5`, `pea_param_n4w2` | parameters set both dimensions; labels `0` and `N-1`, generate-loop element writes |
| `pea_param_nz` (`LO=3, W=3`), `pea_param_nz_lo5w2`, `pea_param_nz_lo0w4` | a parameter sets the base of `[LO+1:LO]` and `[LO:LO+1]`; the labels reach canonical E as raw labels of an `ArraySel` |

Oracles: Xcelium 26.09-s001 (`oracle_xcelium.txt`, through the license gate)
and Icarus Verilog 13.0 (`oracle_iverilog.txt`), each row's testbench
generated by `harness/sv/gen_tb2.py`. They agree on every row except where
Icarus departs from the standard, and those rows carry declarations in
`cases2.json`: Icarus represents an output variable with continuously
assigned bits as a net and gives z in its unassigned bits (`pea_bits`,
`pea_partial`, `pea_xidx`, `pea_param_n3w5`, `pea_param_n4w2`; declaration
`iverilog-packed-element-partial-init`, the lowering recorded in
`docs/sv-oracle-disagreements.md` under "Partial variable initialization"),
and it does not run `pea_oob`, `pea_neg`, `pea_neg1` and every `pea_oor_*`
row except `pea_oor_read_neg` (an elaboration error or a "sorry" for the
out-of-range label, an internal assertion in `elab_lval.cc` for the
procedural writes; `icarus_unavailable` on the rows the model runs, each
binding its exact failure, see `oracle_iverilog.txt`). It gives z for x on
`pea_xlabel`. `pea_xlabel`, `pea_oor_lit` and `pea_oor_read_neg` are refusal
rows (the model refuses them), so the harness runs no simulator on them.
Xcelium is the reference on all of these rows.

`agree.lean` (in `tools/sv_push_gate.txt`) pins every row on the memory route,
canonical E (`PDesign.instantiateE2`), `X.e` and `PDesign.instantiateCoreMem` to
the Xcelium trace, or to its loud refusal, and
pins that the two retained old settle passes (`settleAssignAtBeforeArrayBitSel`
and `settleAssignAtV0`) still give `xx1011` on `pea_2d`: the counterexample to
the previous statement of `CoreMemDesign.settleAssignAt_eq_beforeArrayBitSel`.
`harness/sv/cases2.json` carries 27 of the 29 rows (all but the two `pea_oor_param`
override rows); `tools/ci.sh` runs 25 of them through `diff_test2.py --backend ecanon`
(all but `pea_3d_cell`, which canonical E still refuses, and `pea_partial_net`); the
default `diff_test2.py` run covers run2.  run2 is pinned there and not in `agree.lean`:
it is retiring, and `tools/check_run2_ratchet.sh` admits no new Lean code naming it
(the two `pea_oor_param` override rows, whose `ArraySel` lowering the fix leaves
unchanged by `instLhsLeaf2_eq_V0_or_neg`, are therefore not run on run2).

Seven rows that Icarus does not run (`pea_oob`, `pea_neg`, `pea_oor_bits`,
`pea_oor_param`, `pea_oor_comb`, `pea_oor_ff`, `pea_oor_read`) declare that
version-independently: their `icarus_unavailable` declaration matches any failure at
the compile stage (`"match": "stage"`), not the text of one Icarus build, because
Icarus 12.0 and 13.0 fail on them with different diagnostics (internal assertions
whose file, line and return status differ between builds).

Envelopes: `python3.12 extractors/sv/extract.py --top <row module> <row module>.sv`
from the repository root, one per source file.
