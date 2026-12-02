module c17_bit2 #(parameter int W = 4) (input logic signed [7:0] s, output logic [79:0] y);
  bit signed [W-1:0] v;
  always_comb v = s;
  assign y = {{(80-W){1'b0}}, v};
endmodule
