# C1 v2 audit-7 master comparison after plugin rebuild

The 171 audit-7 rows were run against public master `b9f670d06` and the held tip `6a2ae699e` with Clang 21.1.8, GCC 11.5.0, and lane-owned plugins rebuilt from each source tree.

| tree | MATCH | REFUSE | EXTRACT | DIVERGE | ORACLE |
| --- | ---: | ---: | ---: | ---: | ---: |
| public master | 10 | 29 | 33 | 91 | 8 |
| held tip | 74 | 26 | 45 | 18 | 8 |

| transition | rows |
| --- | ---: |
| DIVERGE → DIVERGE | 18 |
| DIVERGE → EXTRACT | 19 |
| DIVERGE → MATCH | 53 |
| DIVERGE → REFUSE | 1 |
| EXTRACT → EXTRACT | 22 |
| EXTRACT → MATCH | 11 |
| MATCH → MATCH | 10 |
| ORACLE → ORACLE | 8 |
| REFUSE → EXTRACT | 4 |
| REFUSE → REFUSE | 25 |

All 10 public-master MATCH rows remain MATCH on the held tip. The held tip has 64 non-MATCH-to-MATCH transitions and zero public-master right-to-non-MATCH transitions.

## Shared DIVERGE rows

These 18 rows remain DIVERGE on both trees and are not claimed as resolved by the C1 v2 work.

- `c-audit/audit7/att/a02_call_bound_global.c` — master: model refused: unsupported	VLA bound call 'f' is not modeled — held: model refused: unsupported	function-to-pointer decay of a non-function declaration
- `c-audit/audit7/att/b04_goto_reenter_block.c` — master: model refused: unsupported	sizeof: no static ABI size for operand — held: model refused: unsupported	goto skips an initialized block declaration
- `c-audit/audit7/att/b05_goto_back_past_decl.c` — master: model refused: unsupported	sizeof: no static ABI size for operand — held: model refused: unsupported	goto skips an initialized block declaration
- `c-audit/audit7/att/b08_typedef_loop_side_effect.c` — master: model refused: unsupported	unsequenced side effects in assignment — held: model refused: unsupported	unsequenced side effects in assignment
- `c-audit/audit7/att/g01_2d_fill.c` — master: model refused: unsupported	no size for element type 'int[m]' — held: model refused: unsupported	variable-length array 'int[n][m]' lacks element layout
- `c-audit/audit7/att/g09_2d_ptr_row.c` — master: model refused: unsupported	no size for element type 'int[m]' — held: model refused: unsupported	variable-length array 'int[n][m]' lacks element layout
- `c-audit/audit7/att/h01_param_2d.c` — master: model refused: unsupported	variably modified parameter bound evaluation is not modeled — held: model refused: unsupported	no size for element type 'int[n]'
- `c-audit/audit7/att/h02_param_stride_fixed_at_entry.c` — master: model refused: unsupported	variably modified parameter bound evaluation is not modeled — held: model refused: unsupported	no size for element type 'int[m]'
- `c-audit/audit7/att/h08_param_ptr_vla.c` — master: model refused: unsupported	variably modified parameter bound evaluation is not modeled — held: model refused: unsupported	no size for element type 'int[n]'
- `c-audit/audit7/att/l01_alignment_double.c` — master: model refused: unsupported	pointer-integer value requires an unchanged cast back — held: model refused: unsupported	pointer-integer value requires an unchanged cast back
- `c-audit/audit7/att/l02_alignas_vla.c` — master: model refused: unsupported	out of tier: Unsupported — held: model refused: unsupported	out of tier: Unsupported
- `c-audit/audit7/att/o01_strlen_bound.c` — master: model refused: unsupported	VLA bound call 'strlen' is not modeled — held: model refused: unsupported	function-to-pointer decay of a non-function declaration
- `c-audit/audit7/att/o02_call_bound_pure.c` — master: model refused: unsupported	VLA bound call 'three' is not modeled — held: model refused: unsupported	function-to-pointer decay of a non-function declaration
- `c-audit/audit7/att/p11_goto_shadow_name.c` — master: model refused: unsupported	sizeof: no static ABI size for operand — held: model refused: timeout
- `c-audit/audit7/att2/a16_header_global_bound.c` — master: model refused: unsupported	sizeof: no static ABI size for operand — held: model refused: unsupported	unbound declaration 'id18' (name 'optind')
- `c-audit/audit7/att2/b11_goto_shadow_bounded.c` — master: model refused: unsupported	sizeof: no static ABI size for operand — held: model refused: timeout
- `c-audit/audit7/att3/b12_goto_block_label_plain.c` — master: model refused: timeout — held: model refused: timeout
- `c-audit/audit7/att3/b13_goto_block_sizeof_noshadow.c` — master: model refused: unsupported	sizeof: no static ABI size for operand — held: model refused: timeout
