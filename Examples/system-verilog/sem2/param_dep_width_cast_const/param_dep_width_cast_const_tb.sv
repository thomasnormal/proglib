module tb;
  logic [2:0] i_a8;
  wire [2:0] o_y8;
  logic [3:0] i_a16;
  wire [3:0] o_y16;

  param_dep_width_cast_const #(.N(8)) d8(.i_a(i_a8), .o_y(o_y8));
  param_dep_width_cast_const #(.N(16)) d16(.i_a(i_a16), .o_y(o_y16));

  initial begin
    i_a8 = 3'b000; i_a16 = 4'b0000;
    #1 $display("ROW zero o8=%b o16=%b", o_y8, o_y16);
    i_a8 = 3'b001; i_a16 = 4'b0001;
    #1 $display("ROW one o8=%b o16=%b", o_y8, o_y16);
    i_a8 = 3'b110; i_a16 = 4'b1110;
    #1 $display("ROW near_max o8=%b o16=%b", o_y8, o_y16);
    i_a8 = 3'b111; i_a16 = 4'b1111;
    #1 $display("ROW max o8=%b o16=%b", o_y8, o_y16);
    i_a8 = 3'bx01; i_a16 = 4'bx001;
    #1 $display("ROW x o8=%b o16=%b", o_y8, o_y16);
    i_a8 = 3'bz10; i_a16 = 4'bz010;
    #1 $display("ROW z o8=%b o16=%b", o_y8, o_y16);
    $finish;
  end
endmodule
