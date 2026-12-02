// IEEE 1800-2023 §§4.7 and 9.2.2.2.1: a combinational driver and a
// level-sensitive latch wake in the same time slot.  The source is retained
// without lowering so the canonical executor can expose its scheduling wall.
module two_latch_race_e(input logic a, input logic b, output logic y);
  logic gate;
  always_comb gate = ~a;
  always_latch if (gate) y = b;
endmodule
