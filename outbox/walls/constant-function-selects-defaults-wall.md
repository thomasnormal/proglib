# Constant-function indexed part-select wall

Date: 2026-12-19

The neutral clean-room source `setB/constant-function-selects.sv` reaches the
ordinary extractor, but `load_design_sv2` refuses before instantiation. The
exact loader message is

```
our defaults elaboration disagrees with the envelope's `resolved` metadata
(Lean vs slang differential):
localparam 'WORDS': constant function 'words': unsupported node
'RangeSelectExpression:dynamic-indexed' in a constant context
```

The parser envelope retains the source-shaped `RangeSelectExpression` and the
extractor reports `RangeSelectExpression:dynamic-indexed`. No simulator or
admission claim is made. This is a loader/elaboration differential wall. The
next fix must preserve the loud refusal or add exact constant-function indexed
part-select semantics with a neutral fixture and simulator rows.
