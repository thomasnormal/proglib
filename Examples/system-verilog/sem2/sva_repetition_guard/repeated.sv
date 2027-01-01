module repeated(input logic clk, a, b);
  twice: assert property (@(posedge clk) a[*2] |-> b)
    else $display("FAIL twice %0d", $time);
  go: assert property (@(posedge clk) a[->2] |-> b)
    else $display("FAIL go %0d", $time);
  spaced: assert property (@(posedge clk) a[=2] |-> b)
    else $display("FAIL spaced %0d", $time);
  consequent: assert property (@(posedge clk) a |-> b[*2])
    else $display("FAIL consequent %0d", $time);
  once: assert property (@(posedge clk) a |-> b)
    else $display("FAIL once %0d", $time);
endmodule
