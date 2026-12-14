module dynamic_range_initial_e(input logic [7:0] a, input logic [2:0] i,
                              output logic [3:0] y);
  initial y = a[i +: 4];
endmodule
