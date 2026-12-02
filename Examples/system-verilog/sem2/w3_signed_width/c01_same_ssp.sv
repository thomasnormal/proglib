module c01_same_ssp #(parameter int W = 8)
  (input logic signed [7:0] s, output logic [79:0] y);
  logic signed [W-1:0] v;
  always_comb begin
    v = s;
    y = {{(80-W){1'b0}}, v};
  end
endmodule
