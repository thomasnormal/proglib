module parameter_dependent_sized_constant_e_tb;
  logic d1 = 1'b1;
  logic [1:0] d2 = 2'b10;
  logic [3:0] d4 = 4'b1010;
  logic q1;
  logic [1:0] q2;
  logic [3:0] q4;

  parameter_dependent_sized_constant_e #(.D(1)) u1 (.i_data(d1), .o_data(q1));
  parameter_dependent_sized_constant_e #(.D(2)) u2 (.i_data(d2), .o_data(q2));
  parameter_dependent_sized_constant_e #(.D(4)) u4 (.i_data(d4), .o_data(q4));

  initial begin
    #1;
    $display("ROW q1=%b q2=%b q4=%b", q1, q2, q4);
    $finish;
  end
endmodule
