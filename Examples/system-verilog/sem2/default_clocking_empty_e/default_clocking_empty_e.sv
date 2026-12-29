module default_clocking_empty_e(
  input logic clk,
  input logic d,
  output logic q
);
  default clocking cb @(posedge clk); endclocking
  logic r;
  always_ff @(posedge clk) r <= d;
  assign q = r;
endmodule
