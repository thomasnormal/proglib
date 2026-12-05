// Issue 13 schedule battery (r3 audit (clean-room)): latch on the clock two levels down, flop at the top samples it (4.7 race)
module a25_leaf(input logic c, d, output logic y);
  always_latch if (c) y = d;
endmodule
module a25_mid(input logic cc, dd, output logic yy);
  a25_leaf l(.c(cc), .d(dd), .y(yy));
endmodule
module a25_two_level_latch(input logic clk, d, output logic y, q);
  a25_mid m(.cc(clk), .dd(d), .yy(y));
  always_ff @(posedge clk) q <= y;
endmodule
