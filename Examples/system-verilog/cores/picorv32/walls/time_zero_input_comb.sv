// Clean-room witness for the canonical-E time-zero wall.
// The first module reads an input in always_comb.  The second keeps the
// always_comb body independent of inputs.  Neither testbench drives a clock
// edge at time zero.
module time_zero_input_comb (input logic clk, input logic d, output logic q);
  logic sampled;
  always_comb sampled = d;
  always_ff @(posedge clk) q <= sampled;
endmodule

module time_zero_comb_no_input (input logic clk, input logic d, output logic q);
  logic next_q;
  always_comb next_q = ~q;
  always_ff @(posedge clk) q <= d & next_q;
endmodule
