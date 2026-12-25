// IEEE 1800-2017 §§6.21 and 10.9.1: declaration assignment pattern.
module assignment_pattern_decl_initializer #(parameter int D = 3)
  (output logic [7:0] y);
  logic [7:0] a[0:D-1] = '{default:1'b1};
  assign y = a[0];
endmodule
