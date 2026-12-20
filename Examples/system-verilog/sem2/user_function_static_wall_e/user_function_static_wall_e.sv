// Source-shaped user-function call with a procedural local declaration.
module user_function_static_wall_e(
    input logic clk,
    input logic [3:0] data_in,
    output logic [3:0] data_out
);
  function automatic logic [3:0] increment(input logic [3:0] value);
    increment = value + 4'd1;
  endfunction
  always_ff @(posedge clk) begin
    logic [3:0] temporary;
    temporary = increment(data_in);
    data_out <= temporary;
  end
endmodule
