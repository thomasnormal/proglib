# Package-array constant-function wall

This neutral source places a package packed-struct array lookup inside a
constant function called by a `localparam`, under IEEE 1800-2023 §§11.2.1 and
13.4.3. The approved Slang envelope retains the source-shaped lookup, while
canonical E refuses with the exact `signal 'P_TBL' in a constant context`
differential status.

The source's intended value is `P_OK = 1`, so simulator rows mirror `i_a`.
Icarus Verilog 13.0 and Xcelium 24.03-s004 provide source-only rows; no
canonical execution row is claimed after loader refusal.
