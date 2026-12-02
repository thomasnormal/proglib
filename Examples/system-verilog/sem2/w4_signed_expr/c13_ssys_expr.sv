module c13_ssys_expr #(parameter int W = 4) (input logic [7:0] a, input logic [7:0] b, output logic [79:0] y);
  logic signed [W-1:0] v;
  always_comb v = $signed(a + b);
  assign y = {{(80-W){1'b0}}, v};
endmodule
