module task_call_fixture(input logic [3:0] a, output logic [3:0] y);
  task automatic step(input logic [3:0] x);
    y = x;
  endtask
  always_comb begin
    y = 4'd0;
    step(a);
  end
endmodule
