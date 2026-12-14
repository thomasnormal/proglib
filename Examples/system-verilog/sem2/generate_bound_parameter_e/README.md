# Bound checker generate-parameter receipt

This source-shaped fixture exercises a bound checker with chained local
parameters, parameter-sized unpacked arrays, a generated assignment, and a
concurrent assertion. Slang extraction and canonical E loading both succeed:
the top design retains its bound checker in the module library, the checker
retains one generate item, and its assertion keeps the `clk` clock and
structured AST.

This is a negative isolation probe for the controller-only bound-generate
boundary. Icarus stops at unsupported SVA syntax before elaboration, so no
simulator oracle result is claimed and no simulator value is substituted for
the loaded parser-shaped design.
