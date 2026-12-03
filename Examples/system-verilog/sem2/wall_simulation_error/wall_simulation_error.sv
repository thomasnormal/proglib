module wall_simulation_error (
  input logic clk,
  input logic fire
);
  always_ff @(posedge clk) begin
    if (fire)
      $error("simulation-only severity");
  end
endmodule
