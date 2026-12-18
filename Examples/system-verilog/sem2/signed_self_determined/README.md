# Signed self-determined comparison typing

This clean-room fixture exercises the signed self-determined comparison rule
from IEEE 1800-2023 §§6.11 and 11.4.5. The operands `a` and `b` are signed
8-bit packed values, so `a < b` compares two's-complement values. The operand
`u` is unsigned, so `u >= 8'h80` compares the same bits as unsigned values.
The source-shaped AST keeps the distinct `s<` and `>=` operators; no cast or
boolean approximation is introduced.

Canonical E, Icarus Verilog 13.0, and Xcelium 24.03-s004 are checked on four
known rows plus four x/z rows at the default width, and at parameter widths
4, 5, and 9. The parameter rows exercise truncation and widening of the
unsigned `8'h80` operand as well as signed negative values. Unknown operands
produce the standard unknown comparison result rather than selecting a
simulator-specific branch. If the Xcelium license or a bounded probe is
unavailable, the checker records that no Xcelium result is claimed.

Run the differential receipt with:

```text
python3 Examples/system-verilog/sem2/signed_self_determined/check.py
```
