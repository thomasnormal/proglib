# Parameter-width packed part-select on the canonical E route

This neutral source keeps `a[W-1:0]` as a parser-shaped packed part-select
while varying the declared output width through the module parameter `W`.
The existing `name.e` entry evaluates the source-shaped expression at `W = 1`,
`4`, and `8`. The semantic-tier `name.sem` remains the existing `Design2`
entry. IEEE 1800-2023 §11.5.1, **Bit-select and part-select addressing**, says
that bit-select and part-select addressing is allowed on packed arrays.
