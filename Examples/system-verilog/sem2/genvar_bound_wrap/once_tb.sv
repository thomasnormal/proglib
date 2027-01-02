module tb;
  logic a;
  wire lo, neg, hi, wrap;
  once #(0) a0(a,lo);
  once #(1) a1(a,neg);
  once #(2) a2(a,hi);
  once #(3) a3(a,wrap);
  task automatic row(input logic x);
    a=x; #1;
    $display("ROW %b %b %b %b %b",a,lo,neg,hi,wrap);
  endtask
  initial begin
    row(0); row(1); row(1'bx); row(1'bz); $finish;
  end
endmodule
