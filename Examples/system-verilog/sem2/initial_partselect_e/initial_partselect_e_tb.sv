module initial_partselect_e_tb;
  logic [7:0] a;
  logic [3:0] y;
  initial_partselect_e dut(.a(a), .y(y));
  initial begin
    #1;
    $display("ROW a=%b y=%b", a, y);
    if (y !== 4'bxxxx) $fatal(1, "expected y=x");
    $finish;
  end
endmodule
