module tb;
  logic clk = 0, a, b;
  repeated dut(.*);
  task automatic row(input logic x, y);
    {a,b} = {x,y};
    #5 clk=1; #5 clk=0;
  endtask
  initial begin
    row(1,0);
    row(0,0);
    if ($test$plusargs("SHORT")) begin
      $display("DONE");
      $finish;
    end
    row(1,0);
    row(1,1);
    row(0,0);
    row(1,1'bx);
    row(1,1'bz);
    row(1'bx,0);
    row(1'bz,0);
    row(1,0);
    row(1,0);
    row(0,1);
    $display("DONE");
    $finish;
  end
endmodule
