module signed_self_determined #(
  parameter int W = 8
) (
  input  logic signed [W-1:0] a,
  input  logic signed [W-1:0] b,
  input  logic        [W-1:0] u,
  output logic               signed_lt,
  output logic               unsigned_ge
);
  assign signed_lt = (a < b);
  assign unsigned_ge = (u >= 8'h80);
endmodule
