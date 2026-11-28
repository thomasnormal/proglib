// IEEE 1800-2023 §9.2.2.3: a level-sensitive latch is a procedural process.
module n1p_latch2 (input logic en, input logic [7:0] d, output logic [7:0] o);
  always_latch if (en) o = d;
endmodule
