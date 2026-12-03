module iff_event_refusal_negedge(input logic rst, en, d, output logic q);
  always @(negedge rst iff en) q <= d;
endmodule
