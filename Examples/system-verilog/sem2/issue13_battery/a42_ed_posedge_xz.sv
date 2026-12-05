// Issue 13 schedule battery (r3 audit (clean-room)): posedge on 0->x x->1 z->1 0->z, not on 1->z 1->0 z->x
module a42_ed_posedge_xz(input logic t, output logic [3:0] c);
  logic [3:0] cnt = 4'd0;
  always @(posedge t) cnt <= cnt + 4'd1;
  assign c = cnt;
endmodule
