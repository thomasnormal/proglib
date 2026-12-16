module tb;
  logic i1; wire o1;
  logic [1:0] i2; wire [1:0] o2;
  logic [2:0] i3; wire [2:0] o3;
  logic [3:0] i4; wire [3:0] o4;
  logic [7:0] i8; wire [7:0] o8;
  logic [15:0] i16; wire [15:0] o16;

  param_dep_width_cond_const #(.D(1)) d1(.i_data(i1), .o_data(o1));
  param_dep_width_cond_const #(.D(2)) d2(.i_data(i2), .o_data(o2));
  param_dep_width_cond_const #(.D(3)) d3(.i_data(i3), .o_data(o3));
  param_dep_width_cond_const #(.D(4)) d4(.i_data(i4), .o_data(o4));
  param_dep_width_cond_const #(.D(8)) d8(.i_data(i8), .o_data(o8));
  param_dep_width_cond_const #(.D(16)) d16(.i_data(i16), .o_data(o16));

  initial begin
    i1 = 1'bx; i2 = 2'b10; i3 = 3'b101;
    i4 = 4'bx011; i8 = 8'bz0101010; i16 = 16'b0001001000110100;
    #1 $display("ROW d1 o=%b", o1);
    $display("ROW d2 o=%b", o2);
    $display("ROW d3 o=%b", o3);
    $display("ROW d4 o=%b", o4);
    $display("ROW d8 o=%b", o8);
    $display("ROW d16 o=%b", o16);
    $finish;
  end
endmodule
