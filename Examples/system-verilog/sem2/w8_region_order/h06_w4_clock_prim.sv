module h06_w4_clock_prim(input logic clk, d, output logic q);
  logic div = 1'b0, x = 1'b0;
  wire dclk;
  always @(posedge clk) div = ~div;
  and g1(dclk, div, 1'b1);
  always @(posedge clk) x <= d;
  always @(posedge dclk) q <= x;
endmodule
