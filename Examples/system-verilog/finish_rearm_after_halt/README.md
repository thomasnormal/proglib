# Finish stops a ready re-arming process

IEEE 1800-2023 §§4.4, 4.7 and 20.2 require `$finish` to end the simulation after preserving the output already produced. The source has a clock generator, a posedge process that re-arms after each body, and an initial process that prints at time 25 and calls `$finish`.

Icarus 13.0 and Xcelium 26.09 print `done 2` for this source. The timed scheduler now also prints `done 2` and terminates. Before the repair, the halted output left the ready process in the Active queue, so the slot exhausted fuel instead of ending.
