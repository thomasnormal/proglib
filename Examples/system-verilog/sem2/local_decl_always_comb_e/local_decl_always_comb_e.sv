module local_decl_always_comb_e(input logic [3:0] a, output logic [3:0] y);
  always_comb begin
    logic [3:0] tmp;
    tmp = a;
    y = tmp;
  end
endmodule
