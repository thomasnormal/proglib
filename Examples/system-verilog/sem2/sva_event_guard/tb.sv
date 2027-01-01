module tb;
  logic clk=0, en, a, b;
  guarded dut(.*);
  task automatic row(input logic enable, antecedent, consequent);
    {en,a,b} = {enable,antecedent,consequent};
    #5 clk=1; #5 clk=0;
  endtask
  initial begin
    row(0,1,0);
    row(1,1,0);
    row(1,1,1);
    row(1,0,0);
    row(1,1,1'bx);
    row(1,1,1'bz);
    row(1,1'bx,0);
    row(1,1'bz,0);
    row(1'bx,1,0);
    row(1'bz,1,0);
    $display("DONE");
    $finish;
  end
endmodule
