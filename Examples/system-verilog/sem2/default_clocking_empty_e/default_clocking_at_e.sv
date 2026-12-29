module m(input logic clk, input logic d, output logic q);
  default clocking cb @(posedge clk); endclocking
  always @(cb) q = d;
endmodule
