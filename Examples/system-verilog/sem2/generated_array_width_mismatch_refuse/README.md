# Generated-array width mismatch refusal

The generated assignment writes an 8-bit `state[i+1]` element from a
16-bit conditional expression when `W=8` and `XW=16`. IEEE 1800-2023 §§6.11
and 11.8 require assignment-context truncation. The current generated-array
executor does not yet preserve that selected-target context, so the ordinary
route refuses `Resize:target-narrower-than-expression` instead of admitting a
wrong value. The three-state rows are retained as a regression boundary.
