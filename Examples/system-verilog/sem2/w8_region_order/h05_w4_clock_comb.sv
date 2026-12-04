module h05_w4_clock_comb(input logic clk, d, output logic q);
  logic div = 1'b0, x = 1'b0, dclk;
  always @(posedge clk) div = ~div;
  always_comb dclk = div;
  always @(posedge clk) x <= d;
  always @(posedge dclk) q <= x;
endmodule
