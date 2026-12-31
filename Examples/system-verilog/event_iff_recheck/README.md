# Named-event `iff` guard containment

IEEE 1800-2023 §9.4.2.3 applies the `iff` condition to a named event control. The source at line 6 uses `always @(ev iff en)`. The first trigger at line 11 occurs while `en` is zero and must be ignored. The second trigger at line 13 occurs after `en` is one and must increment `n` once.

Xcelium 26.09 prints `n=1`. Icarus 13.0 reports a syntax error for `iff` on a named event, so no Icarus value is claimed. The prior loader erased the guard and the timed scheduler printed `n=2`. This packet keeps the unsupported form loud as `SignalEventControl:iff` until a guarded named-event registration is represented.
