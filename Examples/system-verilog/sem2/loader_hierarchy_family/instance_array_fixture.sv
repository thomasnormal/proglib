module instance_array_child(input logic a, output logic y);
  assign y = a;
endmodule

module instance_array_fixture(input logic a, output logic [1:0] y);
  instance_array_child child[2] (.a(a), .y(y));
endmodule
