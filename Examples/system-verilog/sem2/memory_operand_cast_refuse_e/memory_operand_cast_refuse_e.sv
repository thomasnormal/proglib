module memory_operand_cast_refuse_e(input logic [1:0] i, output logic [7:0] y);
  logic [7:0] mem [0:3];
  initial begin
    mem[0] = 8'd1;
    y = 8'(mem[i]);
  end
endmodule
