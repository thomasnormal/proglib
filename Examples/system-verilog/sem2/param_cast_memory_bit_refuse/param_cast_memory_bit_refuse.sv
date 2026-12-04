module param_cast_memory_bit_refuse #(
  parameter int unsigned P = 2
) (
  input logic [1:0] i,
  output logic y
);
  logic [7:0] mem [4] = '{8'h01, 8'h00, 8'h02, 8'h00};
  assign y = P'(mem[i][0]);
endmodule
