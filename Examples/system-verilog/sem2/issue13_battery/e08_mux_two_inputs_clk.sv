// Issue 13 schedule battery (issue 13 round 4): clock from a mux of two data inputs (one update changes c1 and the mux output)
module e08_mux_two_inputs_clk(input logic c1, c2, sel, d, output logic q, y);
  logic gclk;
  assign gclk = sel ? c1 : c2;
  always_comb y = c1 ^ d;
  always_ff @(posedge gclk) q <= y;
endmodule
