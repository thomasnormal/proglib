# Default-clocking property admission wall

Date: 2026-12-19

The neutral clean-room source `setB/sva-property-ast-default-clock.sv` reaches
Slang extraction successfully. It declares a default clocking block and a
source-shaped concurrent property:

```systemverilog
default clocking cb @(posedge clk); endclocking
p_default: assert property (a |-> b);
```

The ordinary `load_design_sv2` route refuses before canonical instantiation
with this exact message:

```
E memory route does not yet admit module member 'ClockingBlockSymbol:ClockingBlock (default clocking cb @(posedge clk); endclocking)'
```

This is an admission wall for the retained default-clock declaration. The
property needs a structured parser-native representation and clause-accurate
default-clock semantics before it can load. No simulator or assertion-result
claim is made for this packet.
