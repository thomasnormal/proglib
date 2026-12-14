module packed_chain_initial_e(input logic [1:0][3:0] data, output logic bit_out);
  initial bit_out = data[1][2];
endmodule
