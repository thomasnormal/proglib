# C1 v2 audit-7 shared divergences

The corrected audit-7 replay contains 171 rows. It classifies 74 as `MATCH`,
26 as `REFUSE`, 45 as `EXTRACT`, 18 as `DIVERGE`, and 8 as `ORACLE`.
The public-master comparison classifies every one of the 18 divergent rows
below as divergent as well. They are shared walls, not regressions introduced
by the held C1 v2 tip.

| row | held-tip detail |
| --- | --- |
| `c-audit/audit7/att/a02_call_bound_global.c` | function-to-pointer decay of a non-function declaration |
| `c-audit/audit7/att/b04_goto_reenter_block.c` | goto skips an initialized block declaration |
| `c-audit/audit7/att/b05_goto_back_past_decl.c` | goto skips an initialized block declaration |
| `c-audit/audit7/att/b08_typedef_loop_side_effect.c` | unsequenced side effects in assignment |
| `c-audit/audit7/att/g01_2d_fill.c` | variable-length array `int[n][m]` lacks element layout |
| `c-audit/audit7/att/g09_2d_ptr_row.c` | variable-length array `int[n][m]` lacks element layout |
| `c-audit/audit7/att/h01_param_2d.c` | no size for element type `int[n]` |
| `c-audit/audit7/att/h02_param_stride_fixed_at_entry.c` | no size for element type `int[m]` |
| `c-audit/audit7/att/h08_param_ptr_vla.c` | no size for element type `int[n]` |
| `c-audit/audit7/att/l01_alignment_double.c` | pointer-integer value requires an unchanged cast back |
| `c-audit/audit7/att/l02_alignas_vla.c` | construct is outside the current tier |
| `c-audit/audit7/att/o01_strlen_bound.c` | function-to-pointer decay of a non-function declaration |
| `c-audit/audit7/att/o02_call_bound_pure.c` | function-to-pointer decay of a non-function declaration |
| `c-audit/audit7/att/p11_goto_shadow_name.c` | timeout |
| `c-audit/audit7/att2/a16_header_global_bound.c` | unbound parser declaration for `optind` |
| `c-audit/audit7/att2/b11_goto_shadow_bounded.c` | timeout |
| `c-audit/audit7/att3/b12_goto_block_label_plain.c` | timeout |
| `c-audit/audit7/att3/b13_goto_block_sizeof_noshadow.c` | timeout |

This inventory is accounting evidence for the audit boundary. It does not
claim C1 v2 audit readiness. The remaining requirement is to close or
explicitly retain these shared divergences while preserving zero
right-to-wrong and refused-to-wrong transitions against public master.
