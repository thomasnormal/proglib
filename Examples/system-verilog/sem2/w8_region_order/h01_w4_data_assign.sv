module h01_w4_data_assign(input logic clk, d, output logic q);
  logic div = 1'b0, x = 1'b0;
  wire y;
  always @(posedge clk) div = ~div;
  always @(posedge clk) x <= d;
  assign y = x;
  always @(posedge div) q <= y;
endmodule
