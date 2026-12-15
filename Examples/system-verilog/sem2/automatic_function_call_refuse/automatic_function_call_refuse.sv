module automatic_function_call_refuse;
  logic clk = 1'b0;
  logic [7:0] x = 8'bx001z101;
  logic [7:0] q;

  function automatic logic [7:0] reverse8(input logic [7:0] value);
    integer i;
    begin
      reverse8 = '0;
      for (i = 0; i < 8; i = i + 1)
        reverse8[i] = value[7-i];
    end
  endfunction

  always #1 clk = ~clk;

  always @(posedge clk)
    q <= reverse8(x);

  initial begin
    #2 $display("R=%b", q);
    $finish;
  end
endmodule
