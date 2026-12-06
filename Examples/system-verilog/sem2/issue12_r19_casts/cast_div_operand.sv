module cast_div_operand #(parameter int W = 8) (input logic [7:0] a, output logic [3:0] y);
  assign y = W'(a) / 4'd3;
endmodule
