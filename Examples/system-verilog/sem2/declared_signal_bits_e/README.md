# `$bits` of a declared signal in a declaration width

This neutral source applies `$bits` to the declared packed input signal
`signal_value` while declaring the packed output width. IEEE 1800-2023
§20.6.2 defines `$bits` for a data type or expression and says the argument is
not evaluated. The symbolic extractor retains the source-shaped `$bits(Ident)`
query, and the existing constant evaluator obtains the instantiated width from
the declaration environment. Other `$bits` argument shapes remain loud.

The check regenerates the envelope, loads it through `load_design_sv2`, and
compares five known and four-state rows with Icarus Verilog 13.0. Xcelium is
reported only when an oracle run completes.
