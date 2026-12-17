module signed_child_widen #(parameter logic signed [31:0] P = 0)
  (output logic [63:0] value);
  assign value = P;
endmodule

module signed_parent_widen #(parameter logic signed [15:0] P = -1)
  (output logic [63:0] value);
  signed_child_widen #(.P(P)) child(.value(value));
endmodule
