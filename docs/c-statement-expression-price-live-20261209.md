# Live GNU statement-expression wall price

The pinned C1 survey has two sole dynamic refusals for statement-expression
bodies containing declarations or control statements. Both unchanged sources
run under Clang 21.1.8 C23 and GCC C2x at `-O0` and `-O2` with exit status
zero. Clang ASan plus UBSan also exits zero without a diagnostic.

| source | sha256 | native Clang/GCC O0/O2 | model |
| --- | --- | --- | --- |
| `20000703-1.c` | `6e03635f6ee494d6150be8b259217d6ce090c847621f883aa79dc55fc796f41c` | 0 / 0 / 0 / 0 | refusal: statement-expression body contains a declaration or control statement |
| `20020320-1.c` | `cdf69204f42c77546d2c3ffb80dde55879a02d0ad6c1b79b038cbd9f7ebf4d59` | 0 / 0 / 0 / 0 | same refusal |

These are GNU statement expressions `({ ... })`, not C23 expressions. Their
bodies contain declarations and aggregate temporaries whose lifetime and value
rules are GNU extensions. The approved C extractor retains the parser node, and
the evaluator refuses it explicitly. A native value is not a C23 semantics
result. The rows are retained as a profile-boundary battery for a future
separately specified GNU mode.

No semantic change or survey flip is claimed. Any future extension must name
the GNU clause/profile, preserve parser-node structure, and add lifetime and
aggregate-temporary rows without changing the C23 route.
