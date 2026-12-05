// Issue 13 schedule battery (r3 audit (clean-room)): b82 with the assigns swapped
module b82b_two_state_assign_rev(input logic a, output logic c);
  bit b;
  assign c = b;
  assign b = a;
endmodule
