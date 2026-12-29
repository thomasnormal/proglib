module signed_function_memory_index(input logic signed [1:0] index, output logic [3:0] value, output logic [3:0] unsigned_value);
  logic [3:0] memory [4];
  initial begin memory[0]=4'd1; memory[1]=4'd2; memory[2]=4'd4; memory[3]=4'd7; end
  function automatic logic [3:0] read(input logic signed [1:0] idx);
    read = memory[idx];
  endfunction
  function automatic logic [3:0] read_unsigned(input logic [1:0] idx);
    read_unsigned = memory[idx];
  endfunction
  function automatic logic [3:0] read_stmt(input logic signed [1:0] idx);
    read_stmt = memory[idx];
  endfunction
  function automatic logic [3:0] read_unsigned_stmt(input logic [1:0] idx);
    read_unsigned_stmt = memory[idx];
  endfunction
  assign value = read_stmt(index);
  assign unsigned_value = read_unsigned_stmt(index);
endmodule
