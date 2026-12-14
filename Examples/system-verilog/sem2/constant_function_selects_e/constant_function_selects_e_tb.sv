module constant_function_selects_e_tb;
  wire [3:0] y;
  constant_function_selects_e dut(.y(y));
  initial begin
    #1 $display("ROW y=%b", y);
    $finish;
  end
endmodule
