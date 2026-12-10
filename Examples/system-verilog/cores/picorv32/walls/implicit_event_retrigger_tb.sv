module implicit_event_retrigger_tb;
  logic a;
  logic y;
  implicit_event_retrigger dut(.a(a), .y(y));
  initial begin
    a = 1'b0;
    #1 $display("a=%b y=%b", a, y);
    a = 1'b1;
    #1 $display("a=%b y=%b", a, y);
    $finish;
  end
endmodule
