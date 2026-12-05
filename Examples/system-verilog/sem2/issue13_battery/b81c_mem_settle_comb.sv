// Issue 13 schedule battery (r3 audit (clean-room)): b81 with an always_comb reader of the stale net
module b81c_mem_settle_comb(input logic a, output logic y, z);
  logic m [0:1];
  assign y = m[0];
  always_comb z = ~y;
  assign m[0] = a;
endmodule
