// A packed part-select whose width is a module parameter.
// IEEE 1800-2023 §11.5.1 permits part-select addressing on packed arrays.
module parameter_part_select_e #(parameter int W = 4) (
  input logic [7:0] a,
  output logic [W-1:0] y
);
  assign y = a[W-1:0];
endmodule
