module int32_range(output logic [32:0] y);
  localparam int VALUE = 32'sh7fffffff + 1;
  assign y = VALUE;
endmodule
