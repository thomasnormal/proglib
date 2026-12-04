# Hierarchical value expression wall

The source reads `u.internal_value` across a child instance. The extractor
retains the parser-shaped dotted identifier under IEEE 1800-2023 §23.6, and the
ordinary census reports no parser refusal. Canonical E does not reparse or
flatten the name during execution. Its source-shaped lookup therefore gives the
exact loud result `unknown identifier 'u.internal_value' (not a declared
signal)`.

Both pinned simulators produce `result=1` for the source rows. The receipt
claims those simulator rows while keeping the canonical-E execution boundary
loud.

The Lean receipt in `agree.lean` checks that the retained process contains the
dotted identifier, no lowered child path, and the exact execution refusal.
