module tb;
  logic [4:0] i_a;
  logic [4:0] y0, y3, y7, y31;
  explicit_cast_const_demo #(.ID(0)) d0 (.i_a(i_a), .o_y(y0));
  explicit_cast_const_demo #(.ID(3)) d3 (.i_a(i_a), .o_y(y3));
  explicit_cast_const_demo #(.ID(7)) d7 (.i_a(i_a), .o_y(y7));
  explicit_cast_const_demo #(.ID(31)) d31 (.i_a(i_a), .o_y(y31));
  initial begin
    i_a = 5'b00000; #1; $display("ROW id=0 out=%b", y0);
    i_a = 5'b00101; #1; $display("ROW id=3 out=%b", y3);
    i_a = 5'b10101; #1; $display("ROW id=7 out=%b", y7);
    i_a = 5'bx0101; #1; $display("ROW id=31 out=%b", y31);
    $finish;
  end
endmodule
