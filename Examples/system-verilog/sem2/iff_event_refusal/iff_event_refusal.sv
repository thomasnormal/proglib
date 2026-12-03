module iff_event_refusal(input logic clk, en, d, output logic q);
  always @(posedge clk iff en) q <= d;
endmodule
