module param_cast_signal_refuse #(parameter int unsigned P=2)(input logic [7:0] x, output logic y);
  assign y = (P'(x) == 8'h05);
endmodule
