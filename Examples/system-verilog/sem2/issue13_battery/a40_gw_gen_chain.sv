// Issue 13 schedule battery (r3 audit (clean-room)): clock through a 40-stage generated buffer chain on one vector
module a40_gw_gen_chain #(parameter int N = 40) (input logic clk, a, output logic y, q);
  logic [N:0] c;
  assign c[0] = clk;
  for (genvar k = 0; k < N; k++) begin : g
    assign c[k + 1] = c[k];
  end
  always_comb y = c[N] ^ a;
  always_ff @(posedge clk) q <= y;
endmodule
