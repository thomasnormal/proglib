// IEEE 1800-2023 §10.9.2: named packed-struct assignment pattern in a package localparam.
package assignment_pattern_const_pkg;
  localparam int unsigned W = 4;
  typedef struct packed {
    logic [W-1:0] lo;
    logic [W-1:0] hi;
  } pair_t;
  localparam pair_t DEFAULT_PAIR = '{
    lo: W'(1),
    hi: W'(2)
  };
endpackage

module assignment_pattern_const_refuse (
  input logic sel,
  output assignment_pattern_const_pkg::pair_t y
);
  localparam assignment_pattern_const_pkg::pair_t P =
    assignment_pattern_const_pkg::DEFAULT_PAIR;
  assign y = sel ? P : '0;
endmodule
