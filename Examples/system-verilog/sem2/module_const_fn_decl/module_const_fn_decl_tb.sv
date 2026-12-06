module module_const_fn_decl_tb;
  logic [7:0] y;
  module_const_fn_decl dut(.y(y));
  initial begin
    #1;
    $display("ROW y=%0d", y);
    if (y !== 8) $fatal(1, "expected y=8");
    $finish;
  end
endmodule
