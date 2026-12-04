# D6 time-zero order-dependent obligation receipt

Clean-room source `timezero_order.sv` SHA-256
`f672ecf0df4611459a7df12ad0c1803fef493e02e105de4e18c9843461c13eab`.
Its Slang envelope `timezero_order.sv.json` SHA-256
`51a949417beb8a60b149a7ae9125d560bd176e7f90b8d29c146d3d5d7c3f23df`.

The fixture places an input `clk` edge, an input `sel` update, and the
mandatory `always_comb` time-zero activation in the same active work.  IEEE
1800-2023 §§4.7 and 9.2.2.2.2 leave the relative active-event order open.

| pinned simulator | version | row |
| --- | --- | --- |
| Icarus Verilog | 13.0 (`s20250103-64-gdad78d525`) | `ROW q=x clk=1 sel=1` |
| Xcelium | 24.03-s004 | `ROW q=1 clk=1 sel=1` |

The canonical model disposition for this row is **ORDER-DEPENDENT
OBLIGATION**.  It must quantify over every legal startup order and retain the
result for that order.  The simulator rows are evidence of different
resolutions, not a selected value.  The row is neither a refusal nor an
assertion that either simulator's value is the canonical result.  No
canonical-E definition changes in this slice.
