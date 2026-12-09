program automatic demo_program(input logic clk);
  initial @(posedge clk);
endprogram

module program_instance_fixture(input logic clk);
  demo_program p(clk);
endmodule
