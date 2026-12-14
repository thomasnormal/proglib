module constant_function_pkg_array_struct_e_tb;
  logic [3:0] i_a, o_y;
  constant_function_pkg_array_struct_e d(.i_a(i_a), .o_y(o_y));
  initial begin
    i_a = 4'h0; #1 $display("ROW 0 %h", o_y);
    i_a = 4'hf; #1 $display("ROW f %h", o_y);
    i_a = 4'hx; #1 $display("ROW x %h", o_y);
    i_a = 4'hz; #1 $display("ROW z %h", o_y);
    $finish;
  end
endmodule
