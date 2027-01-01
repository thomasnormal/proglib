module packed_enum_local #(parameter int unsigned N=2)
  (input logic [2*N-1:0] a, output logic y);
  typedef enum logic [N-1:0] {ZERO=0, ONE=1} code_t;
  typedef code_t [1:0] pair_t;
  always_comb begin
    pair_t pair;
    pair=a;
    y=^pair;
  end
endmodule
