package neutral_pkg;
  function automatic logic signed [31:0] count_width(input logic signed [31:0] value);
    logic signed [31:0] result;
    result = 0;
    for (int i = 0; i < value; i++) begin
      result = result + 1;
    end
    return result;
  endfunction
endpackage

module neutral_register #(parameter int W = neutral_pkg::count_width(8)) (
    input logic clk,
    output logic [W-1:0] q
);
  always_ff @(posedge clk) q <= '0;
endmodule
