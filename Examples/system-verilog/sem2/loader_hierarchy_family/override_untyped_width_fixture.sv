module override_untyped_width_child #(parameter W = 1)(
  input logic [3:0] a,
  output logic [40:0] y
);
  assign y = {a, W};
endmodule

module override_untyped_width_fixture(input logic [3:0] a, output logic [40:0] y);
  parameter int N = 8;
  override_untyped_width_child #(.W(N + 1)) child(.a(a), .y(y));
endmodule
