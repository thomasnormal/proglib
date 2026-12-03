/* verilator lint_off DECLFILENAME */
package wall_function_constant_context_pkg;
  function automatic int count_width(input int x);
    int y;
    y = 0;
    for (int i = 0; i < x; i++) begin
      y = y + 1;
    end
    return y;
  endfunction
endpackage
/* verilator lint_on DECLFILENAME */

module wall_function_constant_context #(
  parameter int WIDTH = wall_function_constant_context_pkg::count_width(7)
) (
  input logic clk,
  output logic [WIDTH-1:0] q
);
  always_ff @(posedge clk) begin
    q <= '0;
  end
endmodule
