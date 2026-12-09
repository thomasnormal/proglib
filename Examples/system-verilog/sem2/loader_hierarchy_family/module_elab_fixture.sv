module module_elab_child #(parameter int WIDTH)(
  input logic [WIDTH-1:0] a,
  output logic [WIDTH-1:0] y
);
  assign y = a;
endmodule

module module_elab_fixture(input logic [3:0] a, output logic [3:0] y);
  module_elab_child #(.WIDTH(4)) child(.a(a), .y(y));
endmodule
