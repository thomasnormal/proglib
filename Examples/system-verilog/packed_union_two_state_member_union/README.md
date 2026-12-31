# Packed union two-state member

This fixture is a direct packed-union row for IEEE 1800-2023 §§6.3.1 and
7.3.1. The source writes `8'bxxxx_xxxx` through the four-state member and
reads the same storage through the two-state member.

| source line | check | Icarus 13.0 | Xcelium 26.09-s001 | loader SelfCheck |
| --- | --- | --- | --- | --- |
| 15–18 | `value.four_state = 8'bxxxx_xxxx`, then `observed = value.two_state` | `FAIL observed=xxxxxxxx` | `PASS` | `PASS` |

Icarus produces a value that disagrees with the standard and does not crash.
The row therefore records the simulator disagreement instead of using Icarus
as the expected result. The envelope and proof retain the standard result,
where every x/z bit read through the two-state member converts to zero.
