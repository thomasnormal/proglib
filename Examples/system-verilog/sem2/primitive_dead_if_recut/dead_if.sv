module dead_if(output wire y);
  reg a;
  reg b;
  and g(y, a, b);
  initial begin
    if (1'b0) a = 1'b1;
    if (1'b1) b = 1'b0;
  end
endmodule
