// Clean-room fixture: generate-local parameter in an unpacked dimension.
module generate_localparam_e #(
    parameter int LANES = 2
) (
    input logic clk,
    input logic [7:0] data_in,
    output logic [7:0] data_out
);
  generate
    for (genvar lane = 0; lane < LANES; lane++) begin : generated_lane
      localparam int DEPTH = lane + 1;
      logic [7:0] pipeline [0:DEPTH-1];
      always_ff @(posedge clk)
        pipeline[0] <= data_in;
      if (lane == LANES - 1)
        assign data_out = pipeline[DEPTH-1];
    end
  endgenerate
endmodule
