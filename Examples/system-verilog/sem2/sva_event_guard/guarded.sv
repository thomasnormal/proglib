module guarded(input logic clk, en, a, b);
  default disable iff (!en);
  p_disable: assert property (@(posedge clk) a |-> b)
    else $display("FAIL disable %0d", $time);
  p_iff: assert property (@(posedge clk iff en) disable iff (1'b0) a |-> b)
    else $display("FAIL iff %0d", $time);
  p_override: assert property (@(posedge clk) disable iff (1'b0) a |-> b)
    else $display("FAIL override %0d", $time);
  if (1) begin : nested
    p_nested: assert property (@(posedge clk) a |-> b)
      else $display("FAIL nested %0d", $time);
  end
endmodule
