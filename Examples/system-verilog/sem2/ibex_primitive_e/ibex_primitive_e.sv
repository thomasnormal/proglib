// Clean-room built-in gate analogue of an Ibex primitive dependency.
module ibex_primitive_e(input logic left, input logic right, output logic result);
  and gate(result, left, right);
endmodule

module ibex_primitive_e_check(input logic a, input logic b, output logic y);
  ibex_primitive_e u_gate(.left(a), .right(b), .result(y));
endmodule
