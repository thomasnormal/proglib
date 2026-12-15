module multiple_always_assigns_refuse(input logic clk, input logic a, input logic b,
    output logic q);
  always @(posedge clk) q <= a;
  always @(posedge clk) q <= b;
endmodule
