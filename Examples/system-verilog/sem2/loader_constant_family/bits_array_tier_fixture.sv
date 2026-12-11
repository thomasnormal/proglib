package widths_array_fixture;
  typedef logic [3:0] elem_t;
  localparam elem_t values [0:1] = '{4'h1, 4'h2};
  localparam int WIDTH = $bits(values[0]);
endpackage

module bits_array_tier_fixture(
  input logic [widths_array_fixture::WIDTH-1:0] a,
  output logic [widths_array_fixture::WIDTH-1:0] b
);
  assign b = a;
endmodule
