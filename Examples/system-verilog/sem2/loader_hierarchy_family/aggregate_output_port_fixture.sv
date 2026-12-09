typedef struct { logic [3:0] value; } word_t;
module aggregate_output_leaf(input logic d, output word_t out_word);
  always_comb out_word.value = {4{d}};
endmodule
module aggregate_output_port_fixture(input logic d, output logic [3:0] y);
  word_t state;
  aggregate_output_leaf leaf(.d(d), .out_word(state));
  assign y = state.value;
endmodule
