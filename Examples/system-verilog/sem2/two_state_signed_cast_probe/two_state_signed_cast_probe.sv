module two_state_signed_cast_probe (
  input logic signed [7:0] as,
  input logic [7:0] au,
  output logic [7:0] ys,
  output logic [7:0] yu
);
  always_comb begin
    ys = byte'(as);
    yu = byte'(au);
  end
endmodule
