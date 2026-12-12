module generated_array_width_mismatch_refuse #(
  parameter int W = 16,
  parameter int XW = 16,
  parameter int N = 1
) (
  input logic [XW-1:0] x,
  input logic [XW-1:0] taps,
  output logic [W-1:0] z
);
  logic [W-1:0] state [0:N];
  logic feedback [0:N-1];
  assign state[0] = x;
  genvar i;
  generate
    for (i = 0; i < N; i = i + 1) begin : step
      assign feedback[i] = state[i][0];
      assign state[i+1] = feedback[i] ? (state[i] ^ taps) : state[i];
    end
  endgenerate
  assign z = state[N];
endmodule
