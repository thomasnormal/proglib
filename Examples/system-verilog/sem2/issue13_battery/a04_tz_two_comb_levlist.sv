// Issue 13 schedule battery (r3 audit (clean-room)): level list woken by one comb at T0 reads another comb: y in {x, 0}
module a04_tz_two_comb_levlist(input logic d, output logic y, v, w);
  always_comb v = 1'b1;
  always_comb w = 1'b0;
  always @(v) y = w;
endmodule
