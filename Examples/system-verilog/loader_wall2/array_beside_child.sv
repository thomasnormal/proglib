// An unpacked array in a module that also instantiates another module.
module inv (input logic a, output logic y);
  assign y = ~a;
endmodule
module array_beside_child (
  input logic clk, input logic we, input logic [1:0] a, input logic [7:0] d, output logic [7:0] q
);
  logic [7:0] cell_q [0:3];
  logic nwe;
  inv u (.a(we), .y(nwe));
  always_ff @(posedge clk) if (!nwe) cell_q[a] <= d;
  assign q = cell_q[a];
endmodule
