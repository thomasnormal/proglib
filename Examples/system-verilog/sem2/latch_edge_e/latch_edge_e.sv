// IEEE 1800-2023 §§9.2.2.3 and 9.4.2: a level-sensitive latch feeding
// a sampled edge process. The latch may update q while enabled, and y samples
// q at the rising edge of clk.
module latch_edge_e(input logic clk, en, d, output logic q, y);
  always_latch if (en) q = d;
  always_ff @(posedge clk) y <= q;
endmodule
