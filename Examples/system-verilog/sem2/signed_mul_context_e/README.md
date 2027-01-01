# Signed multiplication keeps the assignment context

This source-shaped fixture exercises a signed multiplication assigned to a
17-bit signed output.  Both operands are signed casts, with widths 8 and 9.
IEEE 1800-2023 §§11.6.1 and 11.8.2 require the assignment context to reach the
multiplication before either operand is evaluated, so the product is formed at
17 bits.  The edge process and unpacked storage keep the canonical-E memory
route in the receipt while the product remains independent of the stored bits.

Icarus Verilog 13.0 and Xcelium 24.03-s004 give 256, 512, −576 and 15
for the four known products in the testbench. A nine-bit multiply followed
by sign extension gives −256, 0, −64 and 15. Both simulators give 17 x bits
for x or z on either operand.

The Lean check exercises both the compiled assignment and the runtime
evaluator. The control module covers unsigned, mixed, equal-width and
explicitly cast products. The outer signing cast fixes its operand width
at nine bits (§6.24.1).

The `signed_results` module checks the two distinct expression rules in
IEEE 1800-2023 §§11.4.3–5, 11.4.7 and 11.8.1. A comparison or logical
operation returns an unsigned bit. Assigning true to four bits yields
`0001`, and assigning an unknown truth value yields `000x`. A signed
power base extends independently of the exponent. With a four-bit
base of −2 and a two-bit unsigned exponent of 3 the eight-bit result is
`11111000`. Zero-extending the base would instead give `10111000`.
