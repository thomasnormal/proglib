# Mixed asynchronous-reset profile

This clean-room source combines `always_ff @(posedge clk or negedge rst)` with
`assign y = q`. Canonical E admits both source-shaped processes. The narrower
`ffResetProfileB` records the edge-only profile, while `ffMixedProfileB`
records the refinement surface that settles the continuous assignment before
applying the edge process.

`agree.lean` checks the structured parser envelope and the nine canonical-E
rows. `check.py` regenerates the envelope, runs that receipt, and compares the
same 0/1/x/z rows against Icarus Verilog 13.0 and Xcelium 24.03-s004.
