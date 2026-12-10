package widths_fixture;
  typedef struct packed { logic [3:0] a; } word_t;
  localparam word_t zero_word = '0;
  localparam int WIDTH = $bits(zero_word.a);
endpackage

module bits_tier_fixture(
  input logic [widths_fixture::WIDTH-1:0] a,
  output logic [widths_fixture::WIDTH-1:0] b
);
  assign b = a;
endmodule
