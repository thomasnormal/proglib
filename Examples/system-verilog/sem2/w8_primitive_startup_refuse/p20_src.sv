module w8v3legal_20_src(input logic clk, input logic d, output logic q);
  wire c; logic x, y, en;
  initial en = 1'b1;
  or g(c, d, en);
  always @(posedge c) q <= d;
endmodule
