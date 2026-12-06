module enum_param_cast #(parameter int N = 4) (output logic [7:0] y);
  typedef enum logic [N-1:0] {EA = 9, EB = 2} e_t;
  assign y = e_t'(N);
endmodule
