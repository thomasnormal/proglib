# Decimal `$sformatf` width

This clean-room fixture checks that source-string replay preserves the standard decimal field width for `%d`, while `%0d` suppresses padding, for both unsigned `7` and signed `-7`. Icarus Verilog 13.0 and Xcelium 24.03 produce `<  7>`, `<7>`, `<  -7>`, and `<-7>`; the gated self-check must produce the same four lines.
