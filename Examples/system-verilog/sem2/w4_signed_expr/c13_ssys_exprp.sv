module c13_ssys_exprp #(parameter int W = 4) (input logic [7:0] a, input logic [7:0] b, output logic [79:0] y);
  logic signed [W-1:0] v;
  always_comb begin
    v = $signed(a + b);
    y = {{(80-W){1'b0}}, v};
  end
endmodule
