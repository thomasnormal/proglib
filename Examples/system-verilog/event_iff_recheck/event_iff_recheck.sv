module event_iff_recheck;
  event ev;
  bit en = 1'b0;
  int n = 0;

  always @(ev iff en)
    n = n + 1;

  initial begin
    #1 -> ev;
    #1 en = 1'b1;
    -> ev;
    #1 $display("n=%0d", n);
    $finish;
  end
endmodule
