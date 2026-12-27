// A bodyless child module is a cell boundary and remains a loud refusal.
module bodyless_leaf(input logic a, output wire y);
endmodule
module bodyless_generated_instance_e(input logic [3:0] a, output wire [3:0] y);
  for (genvar i = 0; i < 4; i++) begin : g
    bodyless_leaf u(.a(a[i]), .y(y[i]));
  end
endmodule
