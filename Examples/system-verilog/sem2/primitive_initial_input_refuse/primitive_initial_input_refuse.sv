module primitive_initial_input_refuse;
  logic a, b;
  wire y;
  initial begin
    a = 1'b1;
    b = 1'b0;
    #1 $display("ROW y=%b", y);
    $finish;
  end
  and g1(y, a, b);
endmodule
