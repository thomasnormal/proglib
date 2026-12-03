module automatic_function_call_clocked_e #(
  parameter int W = 32
) (
  input logic clk,
  input logic [W-1:0] d,
  output logic [W-1:0] q
);
  function automatic logic [31:0] reverse32(input logic [31:0] value);
    begin
      for (integer b = 0; b < 32; b = b + 1)
        reverse32[b] = value[31-b];
    end
  endfunction
  always_ff @(posedge clk)
    q <= reverse32(d);
endmodule
