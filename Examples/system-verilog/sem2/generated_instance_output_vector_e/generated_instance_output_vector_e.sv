// Generated instance outputs tile one parent vector, IEEE 1800-2023 §§23.3.3, 27.4.
module leaf(input logic a, output wire y);
  assign y = a;
endmodule
module generated_instance_output_vector_e(input logic [3:0] a, output wire [3:0] y);
  for (genvar i = 0; i < 4; i++) begin : g
    leaf u(.a(a[i]), .y(y[i]));
  end
endmodule
