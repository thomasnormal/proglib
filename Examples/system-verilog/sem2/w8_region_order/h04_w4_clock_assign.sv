module h04_w4_clock_assign(input logic clk, d, output logic q);
  logic div = 1'b0, x = 1'b0;
  wire dclk;
  always @(posedge clk) div = ~div;
  assign dclk = div;
  always @(posedge clk) x <= d;
  always @(posedge dclk) q <= x;
endmodule
