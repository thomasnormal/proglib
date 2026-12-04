module constant_reduction(output logic y);
  localparam logic [3:0] VALUE = 4'b1111;
  localparam logic FLAG = &VALUE;
  assign y = FLAG;
endmodule
