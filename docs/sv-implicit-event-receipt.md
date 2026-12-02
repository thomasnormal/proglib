# Implicit event-control receipt

The source-shaped `implicit_clock_event.sv` and `signal_event_control.sv`
fixtures remain loud on the ordinary route with
`Clock:implicit: event-controlled process has no supported edge or implicit
sensitivity semantics`. Their eight Icarus Verilog 13.0 and Xcelium
Verilog 24.03-s004 source rows agree, but no ordinary E value is claimed.

IEEE 1800-2023 §9.4.2 derives an implicit event control from the expression's
read set. The current scalar cycle profile has no transport for that inferred
sensitivity, and its canonical event runner refuses the node before execution.
The `multi_clock_domain.sv` control is separately admitted on the canonical
route and remains owned by the lead's multi-clock semantics work.

This is a retained refusal receipt rather than an implementation item. The
generic queue keeps implicit event transport behind the scheduler and
multi-clock design decisions.
