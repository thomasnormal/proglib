# C1 audit-7 finding coverage

This list maps each audit-7 finding to a source-derived row in the standing
battery. The paths are battery row paths, not hand-written semantic witnesses.

| Finding | Battery program that would catch it | What the row checks |
| --- | --- | --- |
| R1 declaration identity by source offset | `audit7/att2/a16_header_global_bound.c`, with `audit7/att/a07_macro_decls_macro_bound.c` and `audit7/att3/a27_macro_two_ptr_declarators.c` | references crossing headers and macro declarations retain Clang declaration identity |
| R2 silently dropped bound nodes | `audit7/att/a10_charlit_ptr_bound.c` | an unsupported parser child in a bound must refuse at extraction |
| R3 cast bounds evaluated only when they have a write | `audit7/att/c06_zero_cast_bound.c` | a pure cast bound of zero is detected as undefined |
| R4 `typeof` re-evaluates another declarator | `audit7/att2/a21_typeof_reevaluates_postinc.c` | the declarator's side effect occurs once and the later `typeof` reads cached state |
| R5 only the first parameter bound is evaluated | `audit7/att/h05_param_inner_bound_side_effect.c` | every variably modified parameter bound is evaluated at function entry |
| R6 `[static n]` access requirement omitted | `audit7/att/h07_param_static_too_small.c` | a too-small argument is refused as undefined under C23 §6.7.6.3p7 |
| R7 explicit cast loses its conversion | `audit7/att2/q01_explicit_uchar_cast_bound.c` | the parser cast node converts the bound to `unsigned char` |
| R8 unsequenced or unspecified bound order answered once | `audit7/att/d16_sizeof_vla_plus_read_unseq.c` | the model refuses the unsequenced `sizeof` bound/read pair |
| R9 static block-scope VM declaration skips its bound | `audit7/att2/p13_static_ptr_vla_main.c` | the static pointer-to-VLA declaration evaluates its bound at each reach |
| R10 unevaluated `_Generic` operand spuriously refused | `audit5/n6_18_ctrl_generic_not_evaluated.c`, with `audit7/att3/g10_generic_ctrl_unevaluated.c` | the controlling expression's unevaluated bound does not trigger sequencing refusal |
| R11 conversion is not node-for-node | `audit7/att/p01_bound_eq_operator.c` and `audit7/att2/q01_explicit_uchar_cast_bound.c` | relational operators remain their Clang nodes and explicit casts retain their conversion and type |
| R12 parallel/name-keyed logic remains | `audit7/att/a07_macro_decls_macro_bound.c` and `audit7/att3/a27_macro_two_ptr_declarators.c`, plus the no-drop gate over `harness/c_audit_battery.json` | two same-source-location declarations stay distinct and every parser bound node is consumed |
| R13 missing conservativity/process evidence | `audit7/att/a07_macro_decls_macro_bound.c` is the compiled non-trivial conservativity instance. The standing 342-row battery and `docs/c1-v2-conservativity.md` record the before/after classes and intended differences. | the retained legacy route has a concrete equality instance and the audit packet has reproducible counts |

Rows with undefined or unspecified behavior are expected extraction refusals.
Rows with defined behavior carry Clang 21.1.8 and GCC 11.5.0 O0/O2 results in
`harness/c_audit_battery.json`.
