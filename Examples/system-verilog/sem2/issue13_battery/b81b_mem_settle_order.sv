// Issue 13 schedule battery (r3 audit (clean-room)): b81 in source order (control)
module b81b_mem_settle_order(input logic a, output logic y);
  logic m [0:1];
  assign m[0] = a;
  assign y = m[0];
endmodule
