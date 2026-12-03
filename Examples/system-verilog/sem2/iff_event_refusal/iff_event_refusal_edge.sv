module iff_event_refusal_edge(input logic clk, en, d, output logic q);
  always @(edge clk iff en) q <= d;
endmodule
