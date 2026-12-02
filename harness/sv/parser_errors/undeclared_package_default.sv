// Deliberately invalid fixture for the extractor diagnostics boundary.
module undeclared_package_default #(
  parameter int WIDTH = missing_pkg::VALUE
) (output logic [WIDTH:0] y);
  assign y = '0;
endmodule
