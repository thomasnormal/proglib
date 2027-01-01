module tb;
  logic clk, a;
  logic [1:0] bus;
  events dut(clk, bus, a);
  task automatic sample(input logic c, input logic [1:0] v, input logic d);
    a=d;
    #5 clk=c; bus=v;
    #5;
  endtask
  initial begin
    sample(0, 2'b00, 1);
    sample(0, 2'b00, 0);
    sample(0, 2'b10, 1);
    sample(1, 2'b10, 1);
    sample(1, 2'b11, 0);
    sample(1, 2'b11, 0);
    sample(1'bx, 2'bx1, 1'bx);
    sample(1'bz, 2'bz1, 1'bz);
    sample(1'bz, 2'bz1, 0);
    sample(0, 2'b0z, 1);
    sample(1, 2'b1x, 1);
    sample(0, 2'b01, 1);
    $display("DONE");
    $finish;
  end
endmodule
