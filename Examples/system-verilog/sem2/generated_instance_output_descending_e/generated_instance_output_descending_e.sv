// Generated instance outputs exercising indexed and constant packed slices.
module generated_instance_output_descending_leaf(input logic [1:0] a, output wire [1:0] y);
  assign y = a;
endmodule
module generated_instance_output_descending_e(input logic [7:0] a,
    output wire [3:0] y_desc2, output wire [5:0] y_desc3,
    output wire [3:0] y_up2, output wire [5:0] y_up3,
    output wire [3:0] y_range2, output wire [5:0] y_range3);
  // N=2: descending indexed, ascending indexed, and constant ranges.
  for (genvar i = 0; i < 2; i++) begin : g_desc
    generated_instance_output_descending_leaf u(
      .a(a[i*2 +: 2]), .y(y_desc2[3-i*2 -: 2]));
    generated_instance_output_descending_leaf u_up(
      .a(a[i*2 +: 2]), .y(y_up2[i*2 +: 2]));
    generated_instance_output_descending_leaf u_range(
      .a(a[i*2 +: 2]), .y(y_range2[i*2+1:i*2]));
  end
  // N=3: descending indexed, ascending indexed, and constant ranges.
  for (genvar j = 0; j < 3; j++) begin : g_up
    generated_instance_output_descending_leaf u(
      .a(a[j*2 +: 2]), .y(y_desc3[5-j*2 -: 2]));
    generated_instance_output_descending_leaf u_up(
      .a(a[j*2 +: 2]), .y(y_up3[j*2 +: 2]));
    generated_instance_output_descending_leaf u_range(
      .a(a[j*2 +: 2]), .y(y_range3[j*2+1:j*2]));
  end
endmodule
