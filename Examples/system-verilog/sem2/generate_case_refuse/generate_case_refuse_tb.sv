module tb;
  logic [7:0] a = 8'hb5;
  wire [7:0] y;
  f5_26_gencase dut(.a(a), .y(y));
  initial begin
    #1 $display("ROW a=b5 y=%b", y);
    a = 8'hx5; #1 $display("ROW a=x5 y=%b", y);
    a = 8'hzz; #1 $display("ROW a=zz y=%b", y);
    $finish;
  end
endmodule
