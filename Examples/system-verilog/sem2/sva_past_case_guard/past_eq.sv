module past_eq(input logic clk, valid, a, b);
  logical_eq: assert property (@(posedge clk) valid |-> $past(a) == b)
    else $display("FAIL logical_eq %0d", $time);
  case_left: assert property (@(posedge clk) valid |-> $past(a) === b)
    else $display("FAIL case_left %0d", $time);
  case_right: assert property (@(posedge clk) valid |-> b === $past(a))
    else $display("FAIL case_right %0d", $time);
  case_both: assert property (@(posedge clk) valid |-> $past(a) === $past(b))
    else $display("FAIL case_both %0d", $time);
  case_current: assert property (@(posedge clk) valid |-> a === b)
    else $display("FAIL case_current %0d", $time);
endmodule
