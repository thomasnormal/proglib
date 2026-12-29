module m(input logic clk, input logic d, output logic q);
  default clocking cb @(posedge clk); input d; endclocking
  always_ff @(posedge clk) q <= d;
endmodule
