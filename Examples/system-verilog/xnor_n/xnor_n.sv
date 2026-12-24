// The N-bit bitwise XNOR, written with the native operator `~^` (WP-L2, 2026-10-30). The extractor
// preserves `a ~^ b` as a native binary node, so the 4-state table is direct; `proof.lean` proves,
// for every width, that the native
// expression has exactly the IEEE 1800-2023 Table 11-14 value on every bit pair.
module xnor_n #(parameter int N = 4) (
  input  logic [N-1:0] a, b,
  output logic [N-1:0] y
);
  assign y = a ~^ b;
endmodule
