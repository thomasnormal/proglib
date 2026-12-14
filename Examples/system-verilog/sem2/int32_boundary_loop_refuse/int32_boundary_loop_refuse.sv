module int32_boundary_loop(output logic y);
  logic [1:0] bits;
  initial begin
    bits = '0;
    for (int i = 32'sh7ffffffe; i <= 32'sh7fffffff; i++)
      bits[i - 32'sh7ffffffe] = 1'b1;
  end
  assign y = &bits;
endmodule
