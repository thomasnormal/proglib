# Plain event-controlled `always` profile wall

This clean-room fixture isolates the legacy source-level `always @(posedge
clk)` process from `always_ff`, as required by IEEE 1800-2023 §9.2.2.2.1.
The approved Slang extractor retains the parser's event-controlled node; the
canonical E route therefore records a loud `ProceduralBlockSymbol:Always`
refusal rather than silently lowering the source to an edge process.

Both pinned simulators accept and execute the native source.  The checker
covers the initial value, a known edge, no-edge holds, and x/z data sampled on
subsequent positive edges.  Run it with:

```text
python3 Examples/system-verilog/sem2/plain_always_profile_e/check.py
```
