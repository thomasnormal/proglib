# Ternary-indexed unpacked-array target

The ternary index in `m[i ? 0 : 1] = a` is an unpacked-array element target.
The extractor records that parser-shaped boundary as `AssignmentExpression:unpacked-array-element`, preserving the IEEE 1800-2023 §10.3 refusal without parsing retained source text.

Icarus Verilog 13.0 and Xcelium 26.09 accept the design and agree on the runtime values. The canonical evaluator still refuses this dynamic memory target at admission.
