module p09_wire_port_sc_child #(parameter int W = 8) (input wire signed [W-1:0] p, output logic [79:0] y);
  assign y = {{(80-W){1'b0}}, p};
endmodule
module p09_wire_port_sc #(parameter int W = 8) (input logic [7:0] a, input logic [7:0] b, output logic [79:0] y);
  logic signed [7:0] n;
  assign n = $signed(a ^ b);
  p09_wire_port_sc_child #(.W(W)) u (.p(n), .y(y));
endmodule
