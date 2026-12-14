module sva_property_ast_default_clock_e(input logic clk, input logic a, input logic b);
  default clocking cb @(posedge clk); endclocking
  p_default: assert property (a |-> b);
endmodule
