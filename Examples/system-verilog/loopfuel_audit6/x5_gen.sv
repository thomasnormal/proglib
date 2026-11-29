// claim 2: generate bound and packed width from P + 1 (P = INT_MAX): two generate iterations, width 2
module x5_gen #(parameter int P = 2147483647) (input logic [7:0] d, output logic [7:0] o, output logic [31:0] w);
  logic [((P + 1) >>> 28) + 9 : 0] wv;
  for (genvar g = 0; g < ((P + 1) >>> 30) + 4; g++) begin : gg
    assign o[g] = d[g];
  end
  assign wv = '0;
  assign w = $bits(wv);
endmodule
