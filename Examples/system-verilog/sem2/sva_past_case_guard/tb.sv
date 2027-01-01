module tb;
  logic clk=0, valid, a, b;
  past_eq dut(.*);
  task automatic row(input logic en, x, y);
    {valid,a,b}={en,x,y};
    #5 clk=1; #5 clk=0;
  endtask
  initial begin
    row(0,1'bx,1'bx); row(1,1'bx,1'bx);
    if ($test$plusargs("SHORT")) begin $display("DONE"); $finish; end
    row(0,1'bz,1'bz); row(1,1'bz,1'bz);
    row(0,1'bz,1'bx); row(1,1'bz,1'bx);
    row(0,0,0); row(1,0,0);
    row(0,1,1); row(1,1,1);
    row(0,0,1); row(1,0,1);
    $display("DONE"); $finish;
  end
endmodule
