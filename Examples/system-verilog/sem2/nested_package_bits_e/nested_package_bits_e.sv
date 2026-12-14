package nested_package_bits_e_pkg;
  typedef logic [7:0] dim_t;
  typedef struct packed { dim_t dim0; dim_t dim1; } binding_t;
  localparam binding_t binding_zero = '0;
endpackage

module nested_package_bits_e(
    input logic [7:0] d,
    output logic [7:0] q
);
  logic [$bits(nested_package_bits_e_pkg::binding_zero.dim0)-1:0] s;
  assign s = d;
  assign q = d;
endmodule
