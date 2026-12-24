// A ternary index is still an unpacked-array element target.
module unpacked_ternary_target_e(input logic i, a, output logic y0, y1);
  logic m [0:1];
  always_comb m[i ? 0 : 1] = a;
  assign y0 = m[0];
  assign y1 = m[1];
endmodule
