# Fresh C1 replay receipt

This receipt records a fresh replay of the first 300 files in the pinned
`gcc.c-torture/execute` sample. Sources were fetched into the external GPL
corpus cache by their pinned revision and checked against the committed blob
SHA-1 and SHA-256 pins. No source is vendored here.

The pinned Clang 21.1.8 frontend and approved parser plugins produced fresh
envelopes for 270 files. Thirty files were rejected by the approved parser.
The fixed-fuel replay used `c-torture-run` with fuel 1,000,000 and a 30-second
per-file wall.

| verdict | count |
| --- | ---: |
| passed | 216 |
| failed | 0 |
| refused-unsupported | 16 |
| refused-libc | 26 |
| refused-ub | 10 |
| not-ingested | 2 |
| not-parsed | 30 |
| timeout | 0 |
| runner-error | 0 |
| not-fetched | 0 |

The replay initially scored 216/300. After the declaration-predecessor fixes
in `2b2a854bb` and `ab067c1ab`, the same fresh sample scores 236/300 with no
wrong-answer row.
The committed
2,214-row survey headline remains unchanged because this receipt covers only
the named 300-row C1 sample. Restoring the remaining C1-C3 sources is required
before replacing that headline with a fresh full-corpus measurement.

The fresh static wall ranking prices `type-layout` at 154 present rows and 92
sole rows in this 300-file sample. This is a sample price for choosing the next
family. It is not a full-corpus count, and rows with another dynamic first wall
remain separate from the static census.
