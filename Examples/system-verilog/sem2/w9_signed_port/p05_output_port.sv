module p05_output_port_child (input logic signed [7:0] s, output logic signed [7:0] o);
  assign o = s;
endmodule
module p05_output_port #(parameter int W = 4) (input logic signed [7:0] s, output logic [79:0] y);
  logic signed [W-1:0] w;
  p05_output_port_child u (.s(s), .o(w));
  assign y = {{(80-W){1'b0}}, w};
endmodule
