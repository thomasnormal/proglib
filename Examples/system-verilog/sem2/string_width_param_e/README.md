# String parameter in a packed-width declaration

This source-shaped fixture keeps an ordinary `string` parameter in the module
parameter list.  The parameter controls both the packed width of `y` and a
conditional generate arm.  It is retained exactly as parsed by Slang.

Canonical E refuses the default envelope during the loader's defaults
cross-check with the exact diagnostic `decl 'y': unbound parameter 'MODE'`.
The refusal identifies a binding gap for a legal string parameter used by a
parameter-dependent packed declaration.  It is not replaced with a guessed
width or a lowered integer parameter.  IEEE 1800-2023 §§6.20 and 7.4 require
parameter binding and packed dimensions to use the declared parameter value.

Icarus Verilog 13.0 accepts the source with the default `MODE = "on"` and an
`MODE = "off"` override.  Rows cover `a = 0`, `1`, `x`, and `z`, with the
unused high bit of the `off` configuration held at zero.  Xcelium 24.03-s004
reports `z0`, `z1`, `zx`, and `zz` for the default-width `on` instance where
Icarus reports `00`, `01`, `0x`, and `0z`.  The disagreement is retained and no
simulator value is selected as a canonical result.  Xcelium is reported only
when its bounded probe completes and its license is available.
