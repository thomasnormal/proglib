# Package aggregate select inside a constant function wall

Date: 2026-12-19

The neutral clean-room source `aggregate-constant.sv` declares package
constant `p::mask`, reads `p::mask[i]` inside an automatic constant function,
and uses that function to initialize a module localparam. The approved Slang
extractor succeeds. The ordinary `load_design_sv2` route refuses before
instantiation with this exact message:

```
our defaults elaboration disagrees with the envelope's `resolved` metadata
(Lean vs slang differential):
localparam 'v': constant function 'f': package aggregate 'p::mask' in a constant context
```

IEEE 1800-2023 §§6.20.2 and 20.6.2 require constant expressions and define
width queries from parser-resolved expression types. The source is a concrete
package-constant select in a constant-function body. No simulator or admission
result is claimed here. The current boundary must remain a loud refusal until
package aggregate values and their indexed selects are evaluated with the
source-shaped constant-function semantics and differential rows.
