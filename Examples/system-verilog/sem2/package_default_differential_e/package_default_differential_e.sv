package package_default_differential_e_pkg;
  parameter int BASE = 3;
endpackage

module package_default_differential_e_child #(
  parameter int OFFSET = 0,
  parameter int W = package_default_differential_e_pkg::BASE + OFFSET
) (
  input logic [W-1:0] a,
  output logic [W-1:0] y
);
  assign y = a;
endmodule

module package_default_differential_e (
  input logic [2:0] a,
  input logic [4:0] b,
  output logic [2:0] ya,
  output logic [4:0] yb
);
  package_default_differential_e_child #(.OFFSET(0)) default_child (.a(a), .y(ya));
  package_default_differential_e_child #(.OFFSET(2)) offset_child (.a(b), .y(yb));
endmodule
