package package_enum_explicit_cast_pkg;
  typedef enum logic [7:0] { CODE_ZERO = 8'h00, CODE_NATIVE = 8'hA6,
                             CODE_OTHER = 8'h3C } code_t;
  localparam code_t SELECTED = CODE_NATIVE;
endpackage

module package_enum_explicit_cast_e
    (input logic [7:0] a, output logic [15:0] y);
  localparam logic [15:0] P_SELECTED = 16'(package_enum_explicit_cast_pkg::SELECTED);
  localparam logic [15:0] P_OTHER = 16'(package_enum_explicit_cast_pkg::CODE_OTHER);
  assign y = P_SELECTED ^ 16'(a);
endmodule
