package package_parent_child_default_e_pkg;
  parameter int BASE = 3;
endpackage

module package_parent_child_default_e_child #(
  parameter int W = 1
) (
  input logic [W-1:0] a,
  output logic [W-1:0] y
);
  assign y = a;
endmodule

module package_parent_child_default_e_parent #(
  parameter int W = package_parent_child_default_e_pkg::BASE + 1
) (
  input logic [W-1:0] a,
  output logic [W-1:0] y
);
  package_parent_child_default_e_child #(.W(W)) child (.a(a), .y(y));
endmodule

module package_parent_child_default_e (
  input logic [3:0] a,
  input logic [5:0] b,
  output logic [3:0] ya,
  output logic [5:0] yb
);
  package_parent_child_default_e_parent default_parent (.a(a), .y(ya));
  package_parent_child_default_e_parent #(.W(6)) override_parent (.a(b), .y(yb));
endmodule
