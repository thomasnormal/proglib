module tb;
  logic [3:0] i_op;
  wire o_x, o_z;
  explicit_cast_enum_xz_e dut(.i_op(i_op), .o_x(o_x), .o_z(o_z));
  initial begin
    i_op = 4'h0; #1 $display("ROW i=%h x=%b z=%b", i_op, o_x, o_z);
    i_op = 4'hf; #1 $display("ROW i=%h x=%b z=%b", i_op, o_x, o_z);
    $finish;
  end
endmodule
