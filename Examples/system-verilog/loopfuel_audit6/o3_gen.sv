// F3 neighbour OUTSIDE loops: generate bound, packed width and constant index at the boundary
module o3_gen (input logic [7:0] d, output logic [7:0] o, output logic [31:0] w, output logic e);
  logic [((2147483647 + 1) >>> 28) + 9 : 0] wv;
  for (genvar g = 0; g < ((2147483647 + 1) >>> 30) + 4; g++) begin : gg
    assign o[g] = d[g];
  end
  assign wv = '0;
  assign w = $bits(wv);
  assign e = d[((2147483647 + 1) >>> 30) + 3];
endmodule
