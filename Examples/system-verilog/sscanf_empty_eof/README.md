# Empty `$sscanf` input

IEEE 1800-2023 section 21.3.4.3 returns EOF, `-1`, when the input ends before
the first conversion, and the destination keeps its prior value. Icarus 13.0
prints `sscanf-empty-eof result=-1 destination=123`. Xcelium 24.03-s004 prints
`sscanf-empty-eof result=0 destination=123`, which is recorded as a simulator
disagreement with the standard. The extractor and Lean self-check follow the
standard and print the Icarus line.
