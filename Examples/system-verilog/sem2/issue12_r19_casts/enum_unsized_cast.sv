module enum_unsized_cast #(parameter int N = 4) (output logic [7:0] y);
  typedef enum logic [N-1:0] {EA = '1, EB = 0} e_t;
  assign y = e_t'(N);
endmodule
