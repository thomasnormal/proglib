module size_cast_runtime_wall_tb;
  logic [15:0] i_base;
  logic [3:0] i_off;
  wire [15:0] o_sum;
  size_cast_runtime_wall dut(.i_base(i_base), .i_off(i_off), .o_sum(o_sum));
  task automatic row(input logic [15:0] base, input logic [3:0] off);
    begin
      i_base = base;
      i_off = off;
      #1;
      $display("ROW i_base=%b i_off=%b o_sum=%b", i_base, i_off, o_sum);
    end
  endtask
  initial begin
    row(16'h0001, 4'h2);
    row(16'hffff, 4'h1);
    row(16'h1234, 4'hf);
    row(16'hxxxx, 4'h2);
    row(16'h0001, 4'hx);
    row(16'hzzzz, 4'hz);
    $finish;
  end
endmodule
