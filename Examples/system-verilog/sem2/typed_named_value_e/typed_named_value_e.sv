package typed_named_value_pkg;
  typedef struct packed { logic [3:0] value; } field_t;
  typedef struct { field_t field; } record_t;
  typedef record_t record_array_t [0:1];
endpackage
module typed_named_value_repro(input logic [0:0] i, output logic [3:0] result);
  typed_named_value_pkg::record_array_t state;
  always_comb begin
    result = state[i].field.value;
  end
endmodule
