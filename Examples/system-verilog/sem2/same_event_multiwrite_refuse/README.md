# Same-event multiple-write refusal

This parser-native neutral fixture has two ordinary edge-sensitive processes
that blocking-write the same variable on the same `posedge`. Under IEEE
1800-2023 §§4.7 and 10.4.1, the cross-process update order is open, so canonical
E retains a loud `Event:multiple-write` refusal and claims no canonical value.

The differential receipt runs the source through Icarus Verilog 13.0 and, when
available, Xcelium 24.03-s004. Their simulator rows are evidence about the
source-shaped race only. They are not a canonical-E result.
