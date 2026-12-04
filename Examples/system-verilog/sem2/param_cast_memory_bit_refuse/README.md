# Parameter-dependent memory bit-select cast refusal

IEEE 1800-2023 §§6.24.1 and 11.6.1 define the size cast and the
self-determined one-bit memory select. At P=1, 2, 4, and 5, both pinned
simulators produce the selected bit for every index, while the current
containment refuses the parameter-dependent cast at ingestion as
`ConversionExpression:parameter-dependent-width` instead of freezing P at its
default point. This is the regression target for the rejected general cast fix.
