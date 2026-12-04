# C1 v2 standing-red classification after plugin rebuild

Replay source: `harness/c_audit_battery.json`, measured with the lane-owned Clang 21.1.8 plugins and GCC 11.5.0 on 2026-12-04.

The 342-row replay has 192 MATCH, 41 REFUSE, 65 EXTRACT, 35 DIVERGE, and 9 ORACLE. The 113 non-green rows are classified below. A row is non-green when its measured verdict does not satisfy its manifest `expect` field.

| source set | expected | measured | rows |
| --- | --- | --- | ---: |
| audit7 | extract | REFUSE | 4 |
| audit7 | match | DIVERGE | 18 |
| audit7 | match | EXTRACT | 35 |
| audit7 | match | ORACLE | 8 |
| audit7 | refuse | EXTRACT | 10 |
| own | refuse | EXTRACT | 10 |
| prior | extract | DIVERGE | 15 |
| prior | match | DIVERGE | 2 |
| prior | match | EXTRACT | 6 |
| prior | match | ORACLE | 1 |
| prior | refuse | EXTRACT | 4 |

## Ordinary-phase ORACLE rows

The generic `c-differential-tests` phase has eight ORACLE rows. No oracle result is claimed for them.

| row | reason |
| --- | --- |
| `zero-preserving-transcendentals-ieee` | GCC O0 oracle compilation failed |
| `bool-literal` | GCC O0 oracle compilation failed |
| `alignof-aligned-typedef-and-array` | GCC O0 oracle compilation failed |
| `alignof-unevaluated-variable-bound` | GCC O0 oracle compilation failed |
| `gnu-alignof-aligned-declaration` | GCC O0 oracle compilation failed |
| `structured-enum-fixed-underlying-uchar` | GCC O0 oracle compilation failed |
| `canonical-empty-scalar-initializer` | GCC O0 oracle compilation failed |
| `corpus-c23-bool-1` | GCC O0 oracle compilation failed |

## All standing reds

| row | expected | measured | detail |
| --- | --- | --- | --- |
| `c-audit/audit4/v11_two_dim.c` | match | EXTRACT | extract.py: structured probe VLA bound node is not modeled: nested-variable-array-type:int[n][m] |
| `c-audit/audit4/v34_vla_param_call_bound.c` | match | DIVERGE | model refused: unsupported	function-to-pointer decay of a non-function declaration |
| `c-audit/audit4/v38_vla_param_call_in_pointer.c` | match | DIVERGE | model refused: unsupported	function-to-pointer decay of a non-function declaration |
| `c-audit/audit4/v39_ptr_to_2d_vla_inner_side_effect.c` | match | EXTRACT | extract.py: C23 §6.8p4 nested variably modified bound containment |
| `c-audit/audit4/v47_cast_to_ptr_to_vla_side_effect.c` | extract | DIVERGE | extractor accepted a row expected to refuse |
| `c-audit/audit4/v48_sizeof_vla_type_side_effect_in_param_fn.c` | match | EXTRACT | extract.py: C23 §6.8p4 bound evaluation order is unspecified or unsequenced |
| `c-audit/audit4/v50_star_prototype_then_definition.c` | match | EXTRACT | extract.py: parser-provided VLA bound node is not modeled for int[*]: VariableArrayType-without-size-expression:int[*] |
| `c-audit/audit5/n6_03_cast_compound_assign.c` | extract | DIVERGE | extractor accepted a row expected to refuse |
| `c-audit/audit5/n6_04_typeof_vla.c` | extract | DIVERGE | expected extraction refusal 'C23 §6.7.2.5 variably modified typeof containment', got 'extract.py: C23 §6.7.2.5 variably modified typeof operand evaluation is not modeled\n' |
| `c-audit/audit5/n6_05_statement_expression_bound.c` | extract | DIVERGE | extractor accepted a row expected to refuse |
| `c-audit/audit5/n6_09_inner_bound_cast.c` | match | EXTRACT | extract.py: C23 §6.7.6.2p5 cast-to-VLA containment |
| `c-audit/audit5/n6_10_vla_object_inner_side_effect.c` | match | EXTRACT | extract.py: C23 §6.8p4 nested variably modified bound containment |
| `c-audit/audit5/n6_11_compound_literal_ptr_to_vla.c` | extract | DIVERGE | extractor accepted a row expected to refuse |
| `c-audit/audit5/n6_13_sizeof_pointer_to_vla.c` | refuse | EXTRACT | extract.py: parser-provided sizeof pointer-to-VLA evaluation is unspecified |
| `c-audit/audit6/p07_signed_overflow.c` | extract | DIVERGE | extractor accepted a row expected to refuse |
| `c-audit/audit6/p14_typedef_pointer_used_twice.c` | extract | DIVERGE | extractor accepted a row expected to refuse |
| `c-audit/audit6/p15_typedef_same_name_other_function_global.c` | extract | DIVERGE | extractor accepted a row expected to refuse |
| `c-audit/audit6/p16_multiply_overflow_wraps_unsigned_target.c` | extract | DIVERGE | extractor accepted a row expected to refuse |
| `c-audit/audit6/p17_assign_from_other_variable.c` | extract | DIVERGE | extractor accepted a row expected to refuse |
| `c-audit/audit6/p20_division_separate_decls.c` | extract | DIVERGE | extractor accepted a row expected to refuse |
| `c-audit/audit6/p21_remainder_separate_decls.c` | extract | DIVERGE | extractor accepted a row expected to refuse |
| `c-audit/audit6/p22_unsigned_separate_decls.c` | extract | DIVERGE | extractor accepted a row expected to refuse |
| `c-audit/audit6/p23_overflow_separate_decls.c` | extract | DIVERGE | extractor accepted a row expected to refuse |
| `c-audit/audit6/v03_typedef_same_name_other_function.c` | extract | DIVERGE | extractor accepted a row expected to refuse |
| `c-audit/audit6/v08_uchar_compound_wraps_to_zero.c` | refuse | EXTRACT | extract.py: C23 §6.7.6.2p5 VLA bound is non-positive |
| `c-audit/audit6/v09_short_compound_negative.c` | refuse | EXTRACT | extract.py: C23 §6.5p5 signed overflow in VLA bound |
| `c-audit/audit6/v21_typeof_unqual_vla.c` | match | ORACLE | GCC O0 compile failed:  |
| `c-audit/audit6/v23_bound_reads_uninitialized.c` | refuse | EXTRACT | extract.py: C23 §6.3.2.1p2 VLA bound reads an indeterminate object |
| `c-audit/audit7/att/a01_postinc_bound.c` | match | EXTRACT | extract.py: C23 §6.8p4 bound evaluation order is unspecified or unsequenced |
| `c-audit/audit7/att/a02_call_bound_global.c` | match | DIVERGE | model refused: unsupported	function-to-pointer decay of a non-function declaration |
| `c-audit/audit7/att/a04_comma_bound.c` | match | EXTRACT | extract.py: C23 §6.8p4 bound evaluation order is unspecified or unsequenced |
| `c-audit/audit7/att/a05_narrow_compound_bound.c` | match | EXTRACT | extract.py: C23 §6.8p4 bound evaluation order is unspecified or unsequenced |
| `c-audit/audit7/att/a10_charlit_ptr_bound.c` | match | EXTRACT | extract.py: structured probe VLA bound node is not modeled: BinaryOperator |
| `c-audit/audit7/att/a11_sizeof_in_ptr_bound.c` | match | EXTRACT | extract.py: structured probe VLA bound node is not modeled: BinaryOperator |
| `c-audit/audit7/att/a12_charlit_typedef_ptr.c` | match | EXTRACT | extract.py: structured probe VLA bound node is not modeled: BinaryOperator |
| `c-audit/audit7/att/a13_charlit_cast_bound.c` | match | EXTRACT | extract.py: structured probe VLA bound node is not modeled: BinaryOperator |
| `c-audit/audit7/att/a14_charlit_object.c` | match | EXTRACT | extract.py: structured probe VLA bound node is not modeled: BinaryOperator |
| `c-audit/audit7/att/b04_goto_reenter_block.c` | match | DIVERGE | model refused: unsupported	goto skips an initialized block declaration |
| `c-audit/audit7/att/b05_goto_back_past_decl.c` | match | DIVERGE | model refused: unsupported	goto skips an initialized block declaration |
| `c-audit/audit7/att/b06_goto_into_scope.c` | extract | REFUSE | ":"0x55a34d98fbd0","kind":"StructuredType","offset":96,"source_file":"/scratch/thomas-ahle/wt/ls-cpp/harness/c_audit_battery/audit7/att/b06_goto_into_scope.c","type":{"kind":"builtin","name":"int"}},{"end_offset":104,"expr_id":"0x55a34d98fc38","expr_kind":"IntegerLiteral","kind":"StructuredExprType","offset":104,"type":{"kind":"builtin","name":"int"}},{"alignment_bytes":1,"bound_count":1,"bound_exprs":[{"cast":"LValueToRValue","expr_id":"0x55a34d98fcf8","kind":"ImplicitCastExpr","span":{"end_line":2,"end_offset":129,"line":2,"offset":128},"structured_type":{"kind":"builtin","name":"int"},"sub":{"decl_id":"0x55a34d98fbd0","decl_kind":"Var","expr_id":"0x55a34d98fcd8","kind":"DeclRefExpr","name":"n","span":{"end_line":2,"end_offset":129,"line":2,"offset":128},"structured_type":{"kind":"built |
| `c-audit/audit7/att/b08_typedef_loop_side_effect.c` | match | DIVERGE | model refused: unsupported	unsequenced side effects in assignment |
| `c-audit/audit7/att/b09_recursion.c` | match | EXTRACT | extract.py: C23 §6.8p4 bound evaluation order is unspecified or unsequenced |
| `c-audit/audit7/att/c01_zero_bound.c` | refuse | EXTRACT | extract.py: C23 §6.7.6.2p5 VLA bound is non-positive |
| `c-audit/audit7/att/c02_negative_bound.c` | refuse | EXTRACT | extract.py: C23 §6.7.6.2p5 VLA bound is non-positive |
| `c-audit/audit7/att/c06_zero_cast_bound.c` | refuse | EXTRACT | extract.py: C23 §6.7.6.2p5 VLA bound is non-positive |
| `c-audit/audit7/att/c10_div_zero_cast_bound.c` | refuse | EXTRACT | extract.py: C23 §6.5.5p5 VLA bound division or remainder by zero |
| `c-audit/audit7/att/d06_sizeof_deref_postinc_ptr.c` | match | EXTRACT | extract.py: C23 §6.5.3.4p2 side-effecting variably modified sizeof operand is not modeled |
| `c-audit/audit7/att/d07_sizeof_row_after_change.c` | match | EXTRACT | extract.py: structured probe VLA bound node is not modeled: nested-variable-array-type:int[n][m] |
| `c-audit/audit7/att/d08_sizeof_row_index_side_effect.c` | match | EXTRACT | extract.py: C23 §6.5.3.4p2 side-effecting variably modified sizeof operand is not modeled |
| `c-audit/audit7/att/d11_sizeof_ptr_to_vla_type_unspec.c` | refuse | EXTRACT | extract.py: parser-provided sizeof pointer-to-VLA evaluation is unspecified |
| `c-audit/audit7/att/d12_sizeof_2d_inner_side_effect.c` | match | EXTRACT | extract.py: structured probe VLA bound node is not modeled: nested-variable-array-type:int[2][n++] |
| `c-audit/audit7/att/d16_sizeof_vla_plus_read_unseq.c` | refuse | EXTRACT | extract.py: C23 §6.8p4 bound evaluation order is unspecified or unsequenced |
| `c-audit/audit7/att/d18_sizeof_static_const_ctx.c` | extract | REFUSE | eral","kind":"StructuredExprType","offset":140,"type":{"kind":"builtin","name":"int"}},{"alignment_bytes":4,"constant_layout":true,"decl_id":"0x556c35f7cd58","kind":"TypeLayout","offset":143,"size_bytes":4,"token_length":1,"type":"int"},{"decl_id":"0x556c35f7cd58","kind":"StructuredType","offset":143,"source_file":"/scratch/thomas-ahle/wt/ls-cpp/harness/c_audit_battery/audit7/att/d18_sizeof_static_const_ctx.c","type":{"kind":"builtin","name":"int"}},{"end_offset":171,"expr_id":"0x556c35f7ce88","expr_kind":"ImplicitCastExpr","kind":"StructuredExprType","offset":158,"type":{"kind":"builtin","name":"int"}},{"end_offset":171,"expr_id":"0x556c35f7ce68","expr_kind":"UnaryExprOrTypeTraitExpr","kind":"StructuredExprType","offset":158,"type":{"kind":"builtin","name":"unsigned long"}},{"bound_expr" |
| `c-audit/audit7/att/e02_typedef_side_effect_once.c` | match | EXTRACT | extract.py: C23 §6.8p4 bound evaluation order is unspecified or unsequenced |
| `c-audit/audit7/att/e03_typedef_2d.c` | match | EXTRACT | extract.py: structured probe VLA bound node is not modeled: nested-variable-array-type:T |
| `c-audit/audit7/att/e04_array_of_typedef_vla.c` | match | EXTRACT | extract.py: C23 §6.8p4 nested variably modified bound containment |
| `c-audit/audit7/att/e07_typedef_same_name_other_fn.c` | match | EXTRACT | extract.py: C23 §6.8p4 bound evaluation order is unspecified or unsequenced |
| `c-audit/audit7/att/e08_typedef_of_typedef.c` | match | EXTRACT | extract.py: C23 §6.8p4 nested variably modified bound containment |
| `c-audit/audit7/att/g01_2d_fill.c` | match | DIVERGE | model refused: unsupported	variable-length array 'int[n][m]' lacks element layout |
| `c-audit/audit7/att/g02_2d_rows.c` | match | EXTRACT | extract.py: structured probe VLA bound node is not modeled: nested-variable-array-type:int[n][m] |
| `c-audit/audit7/att/g04_2d_fixed_outer.c` | match | EXTRACT | extract.py: structured probe VLA bound node is not modeled: nested-variable-array-type:int[2][m] |
| `c-audit/audit7/att/g05_2d_unsequenced_bounds.c` | refuse | EXTRACT | extract.py: C23 §6.8p4 nested variably modified bound containment |
| `c-audit/audit7/att/g06_2d_unsequenced_read_write.c` | refuse | EXTRACT | extract.py: C23 §6.8p4 nested variably modified bound containment |
| `c-audit/audit7/att/g07_2d_distinct_side_effects.c` | match | EXTRACT | extract.py: C23 §6.8p4 nested variably modified bound containment |
| `c-audit/audit7/att/g08_3d.c` | match | EXTRACT | extract.py: structured probe VLA bound node is not modeled: nested-variable-array-type:int[x][y][z] |
| `c-audit/audit7/att/g09_2d_ptr_row.c` | match | DIVERGE | model refused: unsupported	variable-length array 'int[n][m]' lacks element layout |
| `c-audit/audit7/att/h01_param_2d.c` | match | DIVERGE | model refused: unsupported	no size for element type 'int[n]' |
| `c-audit/audit7/att/h02_param_stride_fixed_at_entry.c` | match | DIVERGE | model refused: unsupported	no size for element type 'int[m]' |
| `c-audit/audit7/att/h04_param_star_prototype.c` | match | EXTRACT | extract.py: parser-provided VLA bound node is not modeled for int[*][*]: VariableArrayType-without-size-expression:int[*][*] |
| `c-audit/audit7/att/h08_param_ptr_vla.c` | match | DIVERGE | model refused: unsupported	no size for element type 'int[n]' |
| `c-audit/audit7/att/j01_two_declarators_order.c` | match | EXTRACT | extract.py: C23 §6.8p4 bound evaluation order is unspecified or unsequenced |
| `c-audit/audit7/att/j04_arg_bound_unsequenced.c` | refuse | EXTRACT | extract.py: parser-provided pure cast VLA bound is not modeled |
| `c-audit/audit7/att/l01_alignment_double.c` | match | DIVERGE | model refused: unsupported	pointer-integer value requires an unchanged cast back |
| `c-audit/audit7/att/l02_alignas_vla.c` | match | DIVERGE | model refused: unsupported	out of tier: Unsupported |
| `c-audit/audit7/att/m01_c23_empty_init.c` | match | ORACLE | GCC O0 compile failed: /scratch/thomas-ahle/wt/ls-cpp/harness/c_audit_battery/audit7/att/m01_c23_empty_init.c: In function ‘main’: |
| `c-audit/audit7/att/m02_vla_init_constraint.c` | extract | REFUSE | kind":"builtin","name":"int"}},{"alignment_bytes":1,"bound_count":1,"bound_exprs":[{"cast":"LValueToRValue","expr_id":"0x55f0bcc82cd0","kind":"ImplicitCastExpr","span":{"end_line":2,"end_offset":111,"line":2,"offset":110},"structured_type":{"kind":"builtin","name":"int"},"sub":{"decl_id":"0x55f0bcc82c10","decl_kind":"Var","expr_id":"0x55f0bcc82cb0","kind":"DeclRefExpr","name":"n","span":{"end_line":2,"end_offset":111,"line":2,"offset":110},"structured_type":{"kind":"builtin","name":"int"},"type":"int"},"type":"int"}],"decl_id":"0x55f0bcc82d58","element_size_bytes":4,"element_type":"int","kind":"TypeLayout","offset":104,"size_bytes":0,"token_length":1,"type":"int[n]"},{"decl_id":"0x55f0bcc82d58","kind":"StructuredType","offset":104,"source_file":"/scratch/thomas-ahle/wt/ls-cpp/harness/c_au |
| `c-audit/audit7/att/m04_compound_literal_vla_constraint.c` | extract | REFUSE | gerLiteral","kind":"StructuredExprType","offset":84,"type":{"kind":"builtin","name":"int"}},{"alignment_bytes":8,"constant_layout":true,"decl_id":"0x55bd71783f18","kind":"TypeLayout","offset":87,"pointee_size_bytes":4,"size_bytes":8,"token_length":1,"type":"int *"},{"decl_id":"0x55bd71783f18","kind":"StructuredType","offset":87,"source_file":"/scratch/thomas-ahle/wt/ls-cpp/harness/c_audit_battery/audit7/att/m04_compound_literal_vla_constraint.c","type":{"kind":"pointer","pointee":{"kind":"builtin","name":"int"}}},{"end_offset":125,"expr_id":"0x55bd71784170","expr_kind":"ImplicitCastExpr","kind":"StructuredExprType","offset":122,"type":{"kind":"builtin","name":"int"}},{"end_offset":125,"expr_id":"0x55bd71784150","expr_kind":"ArraySubscriptExpr","kind":"StructuredExprType","offset":122,"typ |
| `c-audit/audit7/att/n01_typeof_type.c` | match | ORACLE | GCC O0 compile failed: ahle/wt/ls-cpp/harness/c_audit_battery/audit7/att/n01_typeof_type.c:2:45: error: expected ‘;’ before ‘a’ |
| `c-audit/audit7/att/n02_typeof_object_after_change.c` | match | ORACLE | GCC O0 compile failed:  ‘b’ |
| `c-audit/audit7/att/n03_typeof_vm_operand_evaluated.c` | match | ORACLE | GCC O0 compile failed: eof(a[i++]) b; b[0] = 0; return i * 100 + (int)sizeof b; } |
| `c-audit/audit7/att/n06_cast_bound_pure_after_change.c` | match | EXTRACT | extract.py: parser-provided pure cast VLA bound is not modeled |
| `c-audit/audit7/att/o01_strlen_bound.c` | match | DIVERGE | model refused: unsupported	function-to-pointer decay of a non-function declaration |
| `c-audit/audit7/att/o02_call_bound_pure.c` | match | DIVERGE | model refused: unsupported	function-to-pointer decay of a non-function declaration |
| `c-audit/audit7/att/p02_bound_le_with_compound.c` | match | EXTRACT | extract.py: C23 §6.8p4 bound evaluation order is unspecified or unsequenced |
| `c-audit/audit7/att/p03_bound_ge_with_compound.c` | match | EXTRACT | extract.py: C23 §6.8p4 bound evaluation order is unspecified or unsequenced |
| `c-audit/audit7/att/p07_static_ptr_vla.c` | match | EXTRACT | extract.py: parser-provided static variably modified declaration is not modeled |
| `c-audit/audit7/att/p11_goto_shadow_name.c` | match | DIVERGE | model refused: timeout |
| `c-audit/audit7/att2/a16_header_global_bound.c` | match | DIVERGE | model refused: unsupported	unbound declaration 'id18' (name 'optind') |
| `c-audit/audit7/att2/a21_typeof_reevaluates_postinc.c` | match | ORACLE | GCC O0 compile failed: ates_postinc.c:2:60: error: expected ‘;’ before ‘b’ |
| `c-audit/audit7/att2/a23_typedef_typeof_reevaluates.c` | match | ORACLE | GCC O0 compile failed:  int n = 3; int a[n++]; a[0] = 0; typedef typeof(a) T; T b; b[0] = 0; return n; } |
| `c-audit/audit7/att2/a24_cast_typeof_reevaluates.c` | match | ORACLE | GCC O0 compile failed: return n; } |
| `c-audit/audit7/att2/a25_typeof_ptr_after_change.c` | match | ORACLE | GCC O0 compile failed: &b; n = 9; typeof(*p) c; c[0] = 0; return (int)sizeof c; } |
| `c-audit/audit7/att2/b11_goto_shadow_bounded.c` | match | DIVERGE | model refused: timeout |
| `c-audit/audit7/att2/h12_param_two_vm_params.c` | match | EXTRACT | extract.py: C23 §6.8p4 bound evaluation order is unspecified or unsequenced |
| `c-audit/audit7/att2/p13_static_ptr_vla_main.c` | match | EXTRACT | extract.py: parser-provided static variably modified declaration is not modeled |
| `c-audit/audit7/att2/p14_static_ptr_vla_zero.c` | refuse | EXTRACT | extract.py: C23 §6.7.6.2p5 VLA bound is non-positive |
| `c-audit/audit7/att2/p19_bool_bound.c` | match | EXTRACT | extract.py: C23 §6.7.6.2p5 VLA bound is non-positive |
| `c-audit/audit7/att2/q04_long_double_sizeof_vm_operand.c` | match | EXTRACT | extract.py: parser-provided sizeof pointer-to-VLA evaluation is unspecified |
| `c-audit/audit7/att3/b12_goto_block_label_plain.c` | match | DIVERGE | model refused: timeout |
| `c-audit/audit7/att3/b13_goto_block_sizeof_noshadow.c` | match | DIVERGE | model refused: timeout |
| `c-audit/audit7/att3/e09_typedef_charlit_object.c` | match | EXTRACT | extract.py: structured probe VLA bound node is not modeled: BinaryOperator |
| `c-audit/audit7/att3/e10_typedef_charlit_unused.c` | match | EXTRACT | extract.py: parser-provided VLA bound node is not modeled for int[n++ + 'a' - 'a']: BinaryOperator |
| `c-audit/audit7/att3/e11_typedef_sizeof_bound.c` | match | EXTRACT | extract.py: parser-provided VLA bound node is not modeled for int (*)[n++ * (int)sizeof(int)]: BinaryOperator |
| `c1-own/undefined_bound_00.c` | refuse | EXTRACT | extract.py: C23 §6.7.6.2p5 VLA bound is non-positive |
| `c1-own/undefined_bound_01.c` | refuse | EXTRACT | extract.py: C23 §6.7.6.2p5 VLA bound is non-positive |
| `c1-own/undefined_bound_02.c` | refuse | EXTRACT | extract.py: C23 §6.7.6.2p5 VLA bound is non-positive |
| `c1-own/undefined_bound_03.c` | refuse | EXTRACT | extract.py: C23 §6.7.6.2p5 VLA bound is non-positive |
| `c1-own/undefined_bound_04.c` | refuse | EXTRACT | extract.py: C23 §6.7.6.2p5 VLA bound is non-positive |
| `c1-own/undefined_bound_05.c` | refuse | EXTRACT | extract.py: C23 §6.7.6.2p5 VLA bound is non-positive |
| `c1-own/undefined_bound_06.c` | refuse | EXTRACT | extract.py: C23 §6.7.6.2p5 VLA bound is non-positive |
| `c1-own/undefined_bound_07.c` | refuse | EXTRACT | extract.py: C23 §6.7.6.2p5 VLA bound is non-positive |
| `c1-own/undefined_bound_08.c` | refuse | EXTRACT | extract.py: C23 §6.7.6.2p5 VLA bound is non-positive |
| `c1-own/undefined_bound_09.c` | refuse | EXTRACT | extract.py: C23 §6.7.6.2p5 VLA bound is non-positive |
