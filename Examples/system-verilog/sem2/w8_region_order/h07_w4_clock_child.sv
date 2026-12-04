module h07_cap(input logic c, input logic v, output logic o);
  always @(posedge c) o <= v;
endmodule
module h07_w4_clock_child(input logic clk, d, output logic q);
  logic div = 1'b0, x = 1'b0;
  always @(posedge clk) div = ~div;
  always @(posedge clk) x <= d;
  h07_cap u(.c(div), .v(x), .o(q));
endmodule
