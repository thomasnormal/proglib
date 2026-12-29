module m(input logic clk, input logic d, output logic q);
  default clocking cb @(posedge clk); endclocking
  property p; @(cb) d |-> ##1 d; endproperty
endmodule
