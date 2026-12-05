// Issue 13 schedule battery (r3 audit (clean-room)): `edge` of a vector's LSB taken through an assign: only LSB changes count
module a46_ed_edge_vec_lsb(input logic [1:0] v, output logic [3:0] c);
  logic [3:0] cnt = 4'd0;
  logic b;
  assign b = v[0];
  always @(edge b) cnt <= cnt + 4'd1;
  assign c = cnt;
endmodule
