// Issue 13 schedule battery (r3 audit (clean-room)): an assign reads a memory cell a LATER assign drives: y must follow a on every row (10.3, 4.5)
module b81_mem_settle_stale(input logic a, output logic y);
  logic m [0:1];
  assign y = m[0];
  assign m[0] = a;
endmodule
