# Initial part-select base

This clean-room source assigns an input part-select in an `initial` process.
IEEE 1800-2023 §11.5.1 defines the selected packed slice. The ordinary route
retains the parser-shaped part-select and its initial-state execution. Since
the input is unknown when the initial process runs, the canonical receipt
reports `y=xxxx` for known, x, and z stimulus applied after initialization.
