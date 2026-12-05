// Issue 13 schedule battery (r3 audit (clean-room)): edge of a vector = edge of its LSB (9.4.2): x->0 is a negedge: q=x r=1
module a08_tz_comb_vec_lsb(input logic d, output logic q, r, output logic [1:0] v);
  always_comb v = 2'b10;
  always @(posedge v) q <= 1'b1;
  always @(negedge v) r <= 1'b1;
endmodule
