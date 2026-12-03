# Aggregate-member containment receipt

Commit `a8777e40c` removed the self-check evaluator's flattened-name parent
fallback after it answered a packed member inside an unpacked struct with the
whole packed parent. This receipt protects the admitted neighbouring shapes.

The eleven rows use existing parser-preserving envelopes for ordinary packed
and unpacked struct members. They are loaded and run through the same
conformance runner used by the examples. The containment remains a loud
`unknown aggregate member` result when the parser-provided leaf is absent.
