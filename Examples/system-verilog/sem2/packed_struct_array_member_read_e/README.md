# Packed-struct member read from a packed-array element

IEEE 1800-2023 §§7.2.1, 7.4.1, and 11.5.1 require `tbl[0].v` to select the
declared field window. The current E route refuses the composed
element/member node until the W1 `selectWindow` contract is implemented.
The source rows remain simulator evidence and make no E value claim.
