module vector_tb;
  logic [5:0] a;
  wire y2, y3;
  vector #(.N(2)) u2(a[3:0], y2);
  vector #(.N(3)) u3(a, y3);
  task automatic row(input logic [5:0] av);
    a = av; #1;
    $display("ROW %b %b %b", a, y2, y3);
  endtask
  initial begin
    row(6'b000000);
    row(6'b100000);
    row(6'b010000);
    row(6'b100001);
    row(6'bx00000);
    row(6'b0z0000);
    row(6'b000x00);
    row(6'b00000z);
    $finish;
  end
endmodule
