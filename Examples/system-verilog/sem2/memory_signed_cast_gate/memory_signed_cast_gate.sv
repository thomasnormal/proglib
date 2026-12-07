module memory_signed_cast_gate(input logic clk, input logic signed [7:0] d,
    output logic [15:0] q);
  logic signed [7:0] mem [1];
  always_ff @(posedge clk) mem[0] <= d;
  assign q = 16'(mem[0]);
endmodule
