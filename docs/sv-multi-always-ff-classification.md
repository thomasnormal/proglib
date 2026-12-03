# Multiple `always_ff` writers classification

The clean-room source is the unchanged handoff fixture
`wall_multiple_always_assigns.sv`. Two edge processes write the scalar `q`,
one on `posedge clk_a` and one on `posedge clk_b`.

IEEE 1800-2023 §9.2.2.4 defines `always_ff` as a sequential procedure whose
variables written on the left-hand side shall not be written by any other
process. The restriction applies to the variable selected by the assignment.
For an unpacked memory, the longest static prefix rule compares the static
object prefix of each write. Distinct constant words can therefore be
classified separately when their longest static prefixes are disjoint. A
variable index does not establish disjointness. This fixture has no memory
index and both writes target the complete scalar `q`, so the §9.2.2.4
restriction is violated directly.

The approved Slang extractor runs its analysis pass and rejects the source
before producing an envelope with
`MultipleAlwaysAssigns: variable 'q' driven by always_ff procedure cannot be
written to by any other process`.

Measured source behavior uses the unchanged fixture and a five-row testbench.
Icarus Verilog 13.0 accepts and produces `x, 1, 0, x, z` for the time-zero,
`clk_a`, `clk_b`, x-data, and z-data rows. Verilator 5.052 accepts the source
in lint mode. Xcelium 24.03-s004 rejects at elaboration with
`MULAXX: Multiple drivers to always_ff output variable q detected`.

No canonical-E admission is proposed. An admission would require a printed,
named deviation from §9.2.2.4, an explicit scheduling and resolution relation
for simultaneous edges and competing nonblocking updates, and a proof that
the result covers every admissible process order and four-state resolution.
The current single-writer sequential semantics does not provide that relation,
so the correct status is a loud refusal.
