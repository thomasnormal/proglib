// Construct: explicit int'(package enum member) cast in a localparam (IEEE 1800-2023 §§6.19, 6.24.1, 11.2.1).
package enum_width5_pkg;
  typedef enum logic [4:0] {
    M0 = 5'd0,
    M1 = 5'd1,
    M2 = 5'd2
  } enum_t;
endpackage

module enum_width5_cast (
  input logic [7:0] i_a,
  output logic [31:0] o_y
);
  localparam int unsigned K = int'(enum_width5_pkg::M1);
  assign o_y = i_a ^ K;
endmodule
