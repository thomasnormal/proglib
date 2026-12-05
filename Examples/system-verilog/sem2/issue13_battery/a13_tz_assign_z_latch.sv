// Issue 13 schedule battery (r3 audit (clean-room)): if (z) is false: y stays x
module a13_tz_assign_z_latch(input logic d, output logic y);
  logic en;
  assign en = 1'bz;
  always_latch if (en) y = 1'b1;
endmodule
