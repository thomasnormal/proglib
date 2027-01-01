module qualified_tb;
  logic [6:0] a;
  wire y2, y3;
  qualified #(.N(2)) u2(a[4:0],y2);
  qualified #(.N(3)) u3(a,y3);
  task automatic row(input logic [6:0] av);
    a=av; #1;
    $display("ROW %b %b %b",a,y2,y3);
  endtask
  initial begin
    row(7'b0000000);
    row(7'b1000000);
    row(7'b0100000);
    row(7'b1000001);
    row(7'bx000000);
    row(7'b0z00000);
    row(7'b0000x00);
    row(7'b000000z);
    $finish;
  end
endmodule
