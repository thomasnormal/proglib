module events(input logic clk, input logic [1:0] bus, input logic a);
  single: assert property (@(clk) a)
    $display("EVENT single %0d 1",$time); else $display("EVENT single %0d 0",$time);
  vector: assert property (@(bus) a)
    $display("EVENT vector %0d 1",$time); else $display("EVENT vector %0d 0",$time);
  high: assert property (@(posedge bus[1]) a)
    $display("EVENT high %0d 1",$time); else $display("EVENT high %0d 0",$time);
  low: assert property (@(posedge bus[0]) a)
    $display("EVENT low %0d 1",$time); else $display("EVENT low %0d 0",$time);
  scalar: assert property (@(posedge clk) a)
    $display("EVENT scalar %0d 1",$time); else $display("EVENT scalar %0d 0",$time);
  whole: assert property (@(posedge bus) a)
    $display("EVENT whole %0d 1",$time); else $display("EVENT whole %0d 0",$time);
endmodule
