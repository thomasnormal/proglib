# Aggregate-member containment

The self-check route retains parser-shaped `AggregateMember` nodes. Under
IEEE 1800-2023 §7.2.1, a packed structure member is a bit slice of its packed
parent. A missing leaf must remain a named refusal. The evaluator does not
recover a parent by splitting a flattened spelling, because an escaped
identifier can legally collide with that spelling.

The containment receipt runs eleven admitted neighbours through the ordinary
conformance runner. They cover plain integral unpacked-struct fields, nested
structs, whole-struct copies, flat/keyed/nested assignment patterns, fixed
arrays of structs, array field defaults, and array field ordering. All eleven
rows load and print their source `PASS` result. The separate
`selfcheck_aggregate_member_refuse` fixture continues to refuse the missing
packed leaf with `unknown aggregate member 's.f.x'`.

The receipt is loader and semantic-tier regression coverage. Its source
fixtures retain their existing Icarus Verilog 13.0 and Xcelium 24.03-s004
receipts. No simulator value is copied into this receipt.
