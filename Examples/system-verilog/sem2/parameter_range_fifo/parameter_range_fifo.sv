module parameter_range_fifo #(
  parameter int unsigned D = 4,
  parameter int unsigned W = 4
) (
  input logic [W-1:0] d,
  output logic [W-1:0] q
);
  logic [W-1:0] mem [D];
  localparam int LAST = D + 1;
  assign q = mem[0];
endmodule
