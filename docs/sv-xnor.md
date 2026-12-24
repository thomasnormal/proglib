# Bitwise XNOR boundary — retained four-state operator semantics

`BinaryExpression:BinaryXnor` marks the two SystemVerilog spellings `~^` and
`^~` of bitwise XNOR. Signal expressions retain the operator as a native binary
node. Constant one-bit truth-table expressions remain loud.

## Why constant XNOR remains loud

IEEE 1800-2023 §11.4.8 defines XNOR bit by bit over four-state values; `x` and
`z` propagation follows Table 11-14, and `~^` and `^~` are equivalent spellings.
The constant evaluator has separate width and signedness rules that are not yet
measured for XNOR. It therefore refuses constant-position XNOR instead of
guessing a value. Signal expressions use the native four-state evaluator case.

## 2026-10-22 census and decision

The fresh 22,043-path census records `BinaryExpression:BinaryXnor` in **7**
files: **5** are sole refusals and 2 co-occur. Re-elaborating the sole files
with the read-only repricer finds **10** XNOR spans:

| source shape | spans | files |
|---|---:|---:|
| `~^` spelling | 7 | 5 |
| `^~` spelling | 3 | 3 |
| variable operands | 6 | 4 |
| literal operands | 4 | 1 |

The labels overlap. Reproduce the table with:

```text
python3.9 extractors/sv/xnor_reprice.py \
  --corpus /path/to/sv-tests-2/tests
```

The instrument reports syntax only. It does not evaluate truth tables or
collapse four-state values to booleans.

## 2026-10-30: the symbolic tier retains it (WP-L2)

The M0 / self-check tier above is unchanged and still loud. The symbolic (sv-0.2) tier, which svGolf
proves in, now accepts the binary operator in signal expressions as a native `Binary "~^"` node. The
semantic case is exact because slang has already converted both operands to the expression's own type,
and `BinOp.xnor` follows every four-state entry in Table 11-14. A parameter default, localparam or
generate condition remains the loud `BinaryExpression:BinaryXnor` refusal because the constant tier has
separate width rules. A signed operand pair assigned to a wider target keeps the tier's existing
`ConversionExpression:width` refusal. The reduction form `~^a` was already admitted. Evidence is in
`extractors/sv/test_xnor_lowering.py`, `Examples/system-verilog/xnor_n/proof.lean` and the committed
symbolic envelopes. Register entry `ex-xnor`.

