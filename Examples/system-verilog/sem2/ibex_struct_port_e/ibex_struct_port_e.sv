// Clean-room packed-struct port analogue of the Ibex aggregate-port wall.
typedef struct packed {
  logic [3:0] value;
  logic valid;
} ibex_word_t;

module ibex_struct_port_e(input ibex_word_t source, output logic [3:0] result);
  always_comb begin
    result = source.value;
  end
endmodule
