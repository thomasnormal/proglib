module initial_conversion_e_tb;
  logic [7:0] y;
  initial_conversion_e dut(.y(y));
  initial begin
    #1;
    $display("ROW y=%b", y);
    if (y !== 8'h07) $fatal(1, "expected y=7");
    $finish;
  end
endmodule
