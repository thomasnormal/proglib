// Array elements driven by instance outputs; no storage at all.
module inv8 (input logic [7:0] a, output logic [7:0] y);
  assign y = ~a;
endmodule
module array_from_child_output (input logic [15:0] x, output logic [7:0] y);
  logic [7:0] part [0:1];
  for (genvar g = 0; g < 2; g = g + 1) begin : lanes
    inv8 u (.a(x[g*8 +: 8]), .y(part[g]));
  end
  assign y = part[0] ^ part[1];
endmodule
