module child_unit(input logic a, output logic y);
  assign y = a;
endmodule

module child_hierarchy(input logic a, output logic y);
  child_unit u_child(.a(a), .y(y));
endmodule
