// Issue 13 schedule battery (r3 audit (clean-room)): a20 through continuous assignments
module a22_gc_assign_clk_data(input logic clk, a, output logic q, y);
  logic gclk;
  assign gclk = clk;
  assign y = clk ^ a;
  always_ff @(posedge gclk) q <= y;
endmodule
