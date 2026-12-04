module w8v3legal_20_rev(input logic clk, input logic d, output logic q);
  wire c; logic x, y, en;
  initial en = 1'b1;
  always @(posedge c) q <= d;
  or g(c, d, en);
endmodule
