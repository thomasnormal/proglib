// Issue 13 schedule battery (r3 audit (clean-room)): the same input under `edge` and posedge: needs a declared level
module a43_ed_edge_and_posedge(input logic t, output logic [3:0] c1, c2);
  logic [3:0] n1 = 4'd0;
  logic [3:0] n2 = 4'd0;
  always @(edge t) n1 <= n1 + 4'd1;
  always @(posedge t) n2 <= n2 + 4'd1;
  assign c1 = n1;
  assign c2 = n2;
endmodule
