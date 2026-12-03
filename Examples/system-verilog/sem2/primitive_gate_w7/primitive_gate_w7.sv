module primitive_gate_w7(input logic a, b, output wire y, z);
  nand g1(y, a, b);
  nor  g2(z, a, b);
endmodule
