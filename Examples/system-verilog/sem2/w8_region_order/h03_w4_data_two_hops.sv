module h03_w4_data_two_hops(input logic clk, d, output logic q);
  logic div = 1'b0, x = 1'b0, y;
  wire y1;
  always @(posedge clk) div = ~div;
  always @(posedge clk) x <= d;
  assign y1 = x;
  always_comb y = ~y1;
  always @(posedge div) q <= y;
endmodule
