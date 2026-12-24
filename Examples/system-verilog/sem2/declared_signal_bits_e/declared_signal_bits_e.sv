module declared_signal_bits_e (
  input logic [7:0] signal_value,
  output logic [$bits(signal_value)-1:0] result
);
  assign result = signal_value;
endmodule
