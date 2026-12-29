module tb;
  logic signed [1:0] index; logic [3:0] value, unsigned_value;
  signed_function_memory_index dut(index, value, unsigned_value);
  task row(input logic signed [1:0] x);
    begin index=x; #1; $display("ROW %0d %b %b", index, value, unsigned_value); end
  endtask
  initial begin row(-2); row(-1); row(1); $finish; end
endmodule
