// Issue 13 schedule battery (r3 audit (clean-room)): the notes' exact shape: b = x converts to 0, so c = 0
module b82c_two_state_const(input logic a, output logic c);
  bit b;
  assign b = 1'bx;
  assign c = b;
endmodule
