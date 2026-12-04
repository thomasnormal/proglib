module f26_blk_derived_noalias(input logic clk, d, output logic q, x);
  logic div = 1'b0;
  always @(posedge clk) div = ~div;
  always @(posedge clk) x <= d;
  always @(posedge div) q <= x;
endmodule
