# Flow-sensitive `always_comb` case writes

This fixture exercises IEEE 1800-2023 §9.2.2.2.1. The `case` assigns the
temporary `t` on every arm, then `y = t` reads the value written in the same
activation. The later assignment to `t` does not make that read an old-state
read. Canonical E admits the source-shaped body after the flow-sensitive
write analysis, while a case with a missing arm or a partial write remains a
self-read refusal.

The extractor regenerates the committed envelope byte-identically. Icarus
Verilog 13.0 produces the four rows asserted by `agree.lean`. Xcelium was not
run for this fixture, so no Xcelium oracle result is claimed.
