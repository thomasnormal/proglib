module packed_whole #(parameter int N = 2) (input logic [N-1:0] a, output logic [N-1:0] y);
  logic [1:0][N-1:0] r;
  assign r[0] = a;
  always_comb begin
    r[1] = '0;
    y = N'(r);
  end
endmodule
