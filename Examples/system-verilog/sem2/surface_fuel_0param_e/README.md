# Zero-parameter nested generate family

This clean-room source has two nested generate loops and 144 generated bit
assignments. It exercises the surface elaboration fuel without module
parameters; the ordinary route expands every iteration and preserves the
144-bit passthrough. Rows are checked against both pinned simulators.
