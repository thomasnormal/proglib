// Issue 13 schedule battery (r3 audit (clean-room)): always_comb x->1 on an async reset at T0 is a posedge the flop sees: q=0 from T0
module a47_tz_comb_async_reset(input logic clk, d, output logic q, rst);
  always_comb rst = 1'b1;
  always_ff @(posedge clk or posedge rst)
    if (rst) q <= 1'b0; else q <= d;
endmodule
