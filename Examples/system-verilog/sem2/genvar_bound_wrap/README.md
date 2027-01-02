# Signed loop endpoint

The generate loop starts at a signed `int` value V and tests `i < V+1`.
IEEE 1800-2023 §§6.11, 11.6–11.8 and 27.4 govern the addition, comparison
and generate scope. In the first three modes, y must follow a through one
continuous assignment. In the fourth, signed 32-bit and unbounded arithmetic
disagree on whether that assignment exists. The Lean regression requires a
loud geometry refusal at this point.

Each ROW in the bench prints a, followed by y for modes 0 through 3.
Here a ranges over 0, 1, x and z. A wire without a driver is z (§6.6).

| MODE | V | Icarus 13.0 strict | Icarus 13.0 default | Xcelium 26.09 |
| --- | ---: | --- | --- | --- |
| 0 | −2147483648 | a | a | a |
| 1 | −1 | a | a | a |
| 2 | 2147483646 | a | a | a |
| 3 | 2147483647 | z | a | a |

The simulators disagree on the last scope. The test checks the refusal
reason instead of selecting a simulator's output as the expected value.

Run from this directory.

```sh
iverilog -g2012 -gstrict-expr-width -s tb -o sim once.sv once_tb.sv && vvp sim
iverilog -g2012 -s tb -o sim once.sv once_tb.sv && vvp sim
xrun -64bit -sv -top tb once.sv once_tb.sv
```
