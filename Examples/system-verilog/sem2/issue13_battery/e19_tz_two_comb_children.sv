// Issue 13 schedule battery (issue 13 round 4): a01 across hierarchy: two always_comb in children at time zero; one wakes a parent flop that reads the other
module e19_one(output logic o);
  always_comb o = 1'b1;
endmodule
module e19_tz_two_comb_children(input logic d, output logic q, y, g);
  e19_one u1(.o(g));
  e19_one u2(.o(y));
  always @(posedge g) q <= y;
endmodule
