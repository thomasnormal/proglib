package package_param_dependent_width_e_pkg;
  parameter int WIDTH = 8;
  parameter logic [WIDTH-1:0] KEY = 8'h81;
endpackage

module package_param_dependent_width_e(
  input logic [7:0] x,
  output logic [7:0] y
);
  assign y = x ^ package_param_dependent_width_e_pkg::KEY;
endmodule
