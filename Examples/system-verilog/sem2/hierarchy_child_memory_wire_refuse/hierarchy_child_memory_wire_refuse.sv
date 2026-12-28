// Child unpacked memories remain source-shaped through hierarchy and generate.
module hierarchy_child_memory_leaf #(parameter int W = 8, parameter int D = 4) (
    input logic clk, input logic [W-1:0] d, output logic [W-1:0] q);
  logic [W-1:0] mem [0:D-1];
  always_ff @(posedge clk) mem[0] <= d;
  assign q = mem[0];
endmodule

module hierarchy_child_memory_wire_refuse #(parameter int W = 8, parameter int D = 4) (
    input logic clk, input logic [W-1:0] d0, input logic [W-1:0] d1, input logic [1:0] dgen,
    output logic [W-1:0] q0, output logic [W-1:0] q1,
    output wire [1:0] qgen);
  hierarchy_child_memory_leaf #(.W(W), .D(D)) u0(.clk(clk), .d(d0), .q(q0));
  hierarchy_child_memory_leaf #(.W(W), .D(D)) u1(.clk(clk), .d(d1), .q(q1));
  for (genvar i = 0; i < 2; i++) begin : g
    hierarchy_child_memory_leaf #(.W(1), .D(D)) ug(.clk(clk), .d(dgen[i]), .q(qgen[i]));
  end
endmodule
