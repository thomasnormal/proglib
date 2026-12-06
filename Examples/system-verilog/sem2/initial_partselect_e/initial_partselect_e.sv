module initial_partselect_e(input logic [7:0] a, output logic [3:0] y);
  initial y = a[3:0];
endmodule
