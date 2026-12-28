// Control: the same array, no instance.
module array_without_child (
  input logic clk, input logic we, input logic [1:0] a, input logic [7:0] d, output logic [7:0] q
);
  logic [7:0] cell_q [0:3];
  always_ff @(posedge clk) if (we) cell_q[a] <= d;
  assign q = cell_q[a];
endmodule
