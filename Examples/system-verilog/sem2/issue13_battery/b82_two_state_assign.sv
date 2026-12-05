// Issue 13 schedule battery (r3 audit (clean-room)): a 2-state variable holds 0 for x/z (6.11.2): c must be 0 when a is x or z
module b82_two_state_assign(input logic a, output logic c);
  bit b;
  assign b = a;
  assign c = b;
endmodule
