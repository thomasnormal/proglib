# Fixed arrays of untagged unions

This fixture covers a finite fixed unpacked array whose leaf is an equal-width
untagged union. The source is accepted by the pinned simulator oracle, while
canonical self-check currently refuses the flattened aggregate member with the
named `unknown aggregate member` boundary. Mixed-width, tagged, aggregate
initializer, and whole-array forms remain loud until the aggregate store is
modelled without losing the parser-provided path.

Run the receipt from the repository root with:

```sh
lake env lean Examples/system-verilog/fixed_array_unpacked_union/proof.lean
```
