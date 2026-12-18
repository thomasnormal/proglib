module same_event_multiwrite_refuse(
  input logic clk,
  input logic a,
  input logic b,
  output logic y
);
  always @(posedge clk) y = a;
  always @(posedge clk) y = b;
endmodule
