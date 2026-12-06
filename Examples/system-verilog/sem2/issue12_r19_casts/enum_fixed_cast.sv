module enum_fixed_cast #(parameter int N = 5) (output logic [7:0] y);
  typedef enum logic [2:0] {EA = 0, EB = 1} e_t;
  assign y = e_t'(N);
endmodule
