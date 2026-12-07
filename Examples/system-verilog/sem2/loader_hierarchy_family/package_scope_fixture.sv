module loader_array_child(input logic a, output logic y);
  assign y = a;
endmodule

module package_scope_fixture(input logic a, output logic [1:0] y);
  loader_array_child u [1:0](.a(a), .y(y));
endmodule
