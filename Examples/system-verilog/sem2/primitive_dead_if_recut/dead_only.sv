module dead_only(output wire y);
  reg a;
  and g(y, a, 1'b0);
  initial begin
    if (1'b0) a = 1'b1;
  end
endmodule
