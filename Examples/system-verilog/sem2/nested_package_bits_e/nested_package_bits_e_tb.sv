module nested_package_bits_e_tb;
  logic [7:0] d = 8'hA5;
  logic [7:0] q;
  nested_package_bits_e dut (.d, .q);
  initial begin
    #1;
    if (q !== 8'hA5) $fatal(1, "q=%h", q);
    $display("ROW q=%b", q);
    $finish;
  end
endmodule
