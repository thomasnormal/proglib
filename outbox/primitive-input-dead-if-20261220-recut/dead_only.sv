module dead_only(output wire y);
  reg a;
  and g(y, a, 1'b0);
  initial begin
    if (1'b0) a = 1'b1;
    #1 $display("ROW y=%b a=%b", y, a);
    $finish;
  end
endmodule
