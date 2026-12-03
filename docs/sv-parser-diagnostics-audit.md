# Parser-diagnostics audit receipt

The 22 parser-diagnostics fixtures from the audit corpus were rerun with the approved Slang extractor on 2026-12-03. The command shape was `python3 extractors/sv/extract.py --top <top> -o <temporary>.json <fixture>.sv`. The default strict route returned a nonzero status and wrote no envelope for all 21 frontend-error rows. The `pd_e17_x_generate_cond` source has no parser or analysis error and remains a semantic generate-condition refusal, so it is recorded separately.

| fixture | strict result | diagnostic |
|---|---:|---|
| `pd_e01_param_default_undeclared` | error | `pd_e01_param_default_undeclared.sv:1:60: error: use of undeclared identifier 'missing_id'` |
| `pd_e02_param_default_missing_pkg` | error | `pd_e02_param_default_missing_pkg.sv:1:61: error: unknown class or package 'missing_pkg'` |
| `pd_e03_import_missing_pkg` | error | `pd_e03_import_missing_pkg.sv:2:10: error: unknown package 'nopkg'` |
| `pd_e04_missing_include` | error | `pd_e04_missing_include.sv:1:10: error: 'pd_nothere_include.svh': No such file or directory` |
| `pd_e05_syntax` | error | `pd_e05_syntax.sv:2:15: error: expected ';'` |
| `pd_e06_undeclared_in_assign` | error | `pd_e06_undeclared_in_assign.sv:2:18: error: use of undeclared identifier 'undeclared_q'` |
| `pd_e07_unknown_module` | error | `pd_e07_unknown_module.sv:2:3: error: unknown module 'nosuchmod'` |
| `pd_e08_duplicate_decl` | error | `pd_e08_duplicate_decl.sv:3:15: warning: redefinition of 't' with a different type: 'logic[3:0]' vs 'logic[7:0]' [-Wredefinition-different-type]` |
| `pd_e09_two_cont_drivers_var` | error | `pd_e09_two_cont_drivers_var.sv:4:10: error: cannot have multiple continuous assignments to variable 't'` |
| `pd_e10_ff_and_assign` | error | `pd_e10_ff_and_assign.sv:4:28: error: cannot mix continuous and procedural assignments to variable 't'` |
| `pd_e11_pkg_missing_member` | error | `pd_e11_pkg_missing_member.sv:5:28: error: no member named 'B' in package 'pd_e11_pkg'` |
| `pd_e12_undefined_macro` | error | `pd_e12_undefined_macro.sv:2:18: error: unknown macro or compiler directive '`PD_NOPE'` |
| `pd_e13_bad_port_name` | error | `pd_e13_bad_port_name.sv:2:30: warning: input port 'ca' has no connection [-Wunconnected-input-port]` |
| `pd_e14_unpacked_to_packed` | error | `pd_e14_unpacked_to_packed.sv:5:12: error: value of type 'logic[7:0]$[2]' cannot be assigned to type 'logic[7:0]'` |
| `pd_e15_assign_input` | error | `pd_e15_assign_input.sv:2:10: error: cannot assign to input port 'a'` |
| `pd_e16_neg_replication` | error | `pd_e16_neg_replication.sv:2:15: error: value must be positive` |
| `pd_e17_x_generate_cond` | semantic boundary | no frontend diagnostic; generate condition is refused by the loader |
| `pd_e18_error_in_uncalled_fn` | error | `pd_e18_error_in_uncalled_fn.sv:3:16: error: use of undeclared identifier 'zz_missing'` |
| `pd_e19_error_in_other_module` | error | `pd_e19_error_in_other_module.sv:5:18: error: use of undeclared identifier 'missing_r'` |
| `pd_e20_localparam_from_missing_pkg_fn` | error | `pd_e20_localparam_from_missing_pkg_fn.sv:2:22: error: unknown class or package 'nopkg'` |
| `pd_e21_bad_type_in_param` | error | `pd_e21_bad_type_in_param.sv:1:45: error: use of undeclared identifier 'no_such_t'` |
| `pd_e22_include_in_body_missing` | error | `pd_e22_include_in_body_missing.sv:2:12: error: 'pd_nothere_body.svh': No such file or directory` |

The analysis-pass rows are `pd_e09_two_cont_drivers_var`, `pd_e10_ff_and_assign`, and `pd_e15_assign_input`. `pd_e08_duplicate_decl` is the redefinition-with-a-different-type row. Strict extraction now treats those diagnostics as fatal alongside Slang parse, preprocessor, and elaboration errors. The `--allow-diagnostics` escape hatch keeps the partial envelope and carries `SlangError:*` or `SlangAnalysis:*` nodes for diagnostic consumers.

The implementation uses Slang diagnostics and its analysis driver directly. It does not reparse source text.
