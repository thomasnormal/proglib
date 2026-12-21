# Generated localparam boundary receipt

This source-shaped fixture exercises a `for` generate with a per-instance
`localparam`, a parameter-sized unpacked pipeline, and a generated assignment.
The source is retained without lowering. Slang extracts it successfully.

Canonical E admits both explicit parameter points after resolving the
parser-retained `DEPTH` identifier in each generated unpacked dimension. The
`LANES=1` rows are `xxxxxxxx`, `10100101`, `10100101`, `00111100`; `LANES=2`
keeps `data_out` at `xxxxxxxx` because the selected second pipeline element is
never written. Icarus Verilog 13.0 and Xcelium 24.03-s004 produce the same
rows for both source configurations. The former LANES=2 multiple-write refusal
was caused by generated instances sharing the source memory name during name
resolution, not by a second write to one variable.
