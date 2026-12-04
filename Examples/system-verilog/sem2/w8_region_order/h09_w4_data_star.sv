module h09_w4_data_star(input logic clk, d, output logic q);
  logic div = 1'b0, x = 1'b0, y;
  always @(posedge clk) div = ~div;
  always @(posedge clk) x <= d;
  always @* y = x;
  always @(posedge div) q <= y;
endmodule
