module cast_ashr_operand #(parameter int W = 8) (input logic signed [7:0] a, output logic [3:0] y);
  assign y = W'(a) >>> 2;
endmodule
