module dead_if_xz(output wire y);
  reg a;
  reg b;
  and g(y, a, b);
  initial begin
    if (1'b0) a = 1'b1;
    if (1'b1) b = 1'bz;
    #1 $display("ROW y=%b a=%b b=%b", y, a, b);
    $finish;
  end
endmodule
