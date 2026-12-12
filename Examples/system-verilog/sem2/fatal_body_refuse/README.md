# `$fatal` timed-route containment

IEEE 1800-2023 §20.11 makes `$fatal` terminate simulation. The timed route
does not yet model end-of-simulation observations, so it now refuses a design
containing the parser-native fatal task with a named boundary instead of
silently completing it. Icarus Verilog 13.0 and Xcelium 26.09-s001 both report
the fatal termination.
