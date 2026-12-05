# Event control on an interface member

The source uses a parser-native hierarchical event expression, `posedge b.clk`,
where `b` is an interface instance. IEEE 1800-2023 §§9.4.2 and 25.3 permit
the source. The retained event vocabulary has no interface-member clock node,
so extraction refuses it as `SignalEventControl:clock`. The refusal is named
at the construct boundary and never leaks an extractor internal exception. The
symbolic extractor retains the parser event as `AlwaysEvent` with signal
`b.clk` before the ordinary loader reports the interface-instance boundary.

Icarus Verilog 13.0 and Xcelium 24.03-s004 both execute the source row as
`n=1`.
