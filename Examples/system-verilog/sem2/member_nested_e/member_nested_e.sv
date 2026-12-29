typedef struct packed { logic [3:0] value; logic valid; } word_t;
typedef struct { word_t words [0:1]; } bundle_t;
module member_nested_repro(input logic [0:0] i, output logic [3:0] result);
  bundle_t state;
  always_comb begin
    result = state.words[i].value;
  end
endmodule
