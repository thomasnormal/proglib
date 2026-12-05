# Clean-room loader-wall fixture inventory — 2026-12-05

This inventory covers the 51 source fixtures in the current clean-room wall
drop. The parser boundary used for the measurements is pyslang 11.0.0 in
`LanguageVersion.v1800_2023`, corresponding to IEEE 1800-2023. Include search
roots are derived from each source-file list and passed as explicit `-I`
arguments to the approved Slang extractor. No source text is reparsed by a
second frontend.

`WALL-FIXTURES 38 known 13 new` counts source fixtures. A fixture is **known**
when its construct family already has a row in the current wall table. A
fixture is **NEW** when it needs a new family row. The listed receipt files
remain the measurement source. This inventory does not claim a new ordinary
load, run, or simulator result.

## Known families

| current wall-table row | fixtures in the drop |
|---|---|
| constant-evaluation and explicit conversion | `cast_constant.sv`, `current_0241/constant_function_decl.sv`, `current_0241/explicit_conversion.sv`, `current_0241/generate_parameter.sv`, `current_0241/initial_conversion.sv`, `current_0241/unbased_literal.sv`, `generate_chain.sv`, `second_layer/generate_guard_expr.sv`, `second_layer/memory_operand_cast.sv`, `second_layer/untyped_width.sv`, `second_layer/width_cast.sv`, `string_generate_guard.sv` |
| child-instance hierarchy | `current_0241/child_hierarchy.sv`, `current_0241/unknown_child.sv`, `recursive_hierarchy.sv` |
| scheduler and event ordering | `current_0241/multiple_write.sv`, `current_0241/schedule_preemptive.sv`, `current_0241/time_zero.sv`, `multiwrite.sv`, `schedule_race.sv`, `time_zero.sv` |
| packed members, selects, and memory rank | `current_0241/initial_partselect.sv`, `packed_chain.sv`, `second_layer/member_index.sv`, `second_layer/member_range.sv`, `second_layer/nested_memory.sv`, `second_layer/packed_chain.sv`, `second_layer/partsel_base.sv` |
| procedural assignment and function calls | `second_layer/assignment_pattern.sv`, `second_layer/assignment_target.sv`, `second_layer/call_expression.sv`, `second_layer/continuous_assign.sv`, `second_layer/dynamic_range.sv`, `second_layer/function_local_target.sv`, `second_layer/user_function.sv`, `user_function.sv` |
| mixed combinational/clocked process and self-read | `second_layer/comb_clocked_localparam/fixture.sv`, `second_layer/self_read.sv` |

## New families, planned as grouped slices

| new family | fixtures | plan |
|---|---|---|
| zero-width explicit cast | `cast_w0.sv` | retain the parser's non-positive-width diagnostic and add the legal-width boundary rows together with the existing cast family; the zero-width source is a negative oracle receipt because both simulators reject it |
| constant-expression reduction | `current_0241/constant_reduction.sv` | add reduction operators in constant contexts with 0/1/x/z operands and parameter widths |
| frontend division expression | `current_0241/division_expression.sv` | admit or refuse division in the frontend compilation path with §11.4.3 rows, then cover remainder and shift in the same slice |
| INT-class range and loop-boundary arithmetic | `current_0241/int32_boundary_loop.sv`, `current_0241/int32_range.sv`, `int32_range.sv` | use one width-aware evaluator boundary for §6.11 and §6.20, with values just inside and outside the signed 32-bit range |
| aggregate/default expression ingestion | `current_0241/invalid_default.sv` | retain the parser node and give the constant-context loader a named refusal or exact aggregate semantics under §10.9 |
| ordinary parameter binding | `current_0241/unbound_parameter.sv`, `string_width_param.sv` | bind ordinary integer and string parameters through packed declarations and generate guards, with two parameter points and x/z source rows |
| non-integer localparam structural admission | `second_layer/loader_nonint_localparam.sv`, `second_layer/structural_nonint_localparam.sv` | keep the structural route's named v1 boundary or admit the parser-native localparam node as one family |
| stale package-width metadata | `second_layer/loader_unresolved_identifier.sv`, `second_layer/loader_unresolved_package_width.sv` | make envelope metadata and package-qualified width resolution agree, with a stale-envelope refusal test retained |

The next implementation slice is the grouped constant-expression family. The
loader metadata and structural-localparam rows follow it. Scheduler, hierarchy,
function, and member/storage rows are already represented in the wall table and
are not duplicated as separate one-fixture tasks.
