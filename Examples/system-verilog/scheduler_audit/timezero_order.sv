// SPDX-License-Identifier: Apache-2.0
// Clean-room D6 time-zero schedule fixture.  The input edge and the
// mandatory always_comb activation share the time-zero active work.  IEEE
// 1800-2023 §§4.7 and 9.2.2.2.2 leave their ordering open.
module timezero_order_dut(input logic clk, input logic sel, output logic q);
  logic nxt;
  always_comb begin
    if (sel) nxt = 1'b1;
    else nxt = 1'b0;
  end
  always @(posedge clk) q <= nxt;
endmodule

module timezero_order_tb;
  logic clk = 1'b0;
  logic sel = 1'b0;
  logic q;
  timezero_order_dut u(.clk(clk), .sel(sel), .q(q));
  initial begin
    clk = 1'b1;
    sel = 1'b1;
    #1 $display("ROW q=%b clk=%b sel=%b", q, clk, sel);
    $finish;
  end
endmodule
