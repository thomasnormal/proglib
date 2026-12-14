# Packed initial targets

Canonical E's time-zero executor models an `initial` blocking assignment as a
source-shaped §11.5.1 target write.  A packed bit or part select is resolved by
the existing scalar target elaborator and written into the declared vector with
the same LSB-first `LVec.insertAt` window operation used by procedural scalar
assignments.  Thus unknown and high-impedance bits remain four-state values.

This slice admits only `.bitSel` and `.partSel` packed targets.  Concatenation,
aggregate-member, and unpacked-memory initial targets remain explicit refusals;
they require their own target geometry and are not lowered into this case.
