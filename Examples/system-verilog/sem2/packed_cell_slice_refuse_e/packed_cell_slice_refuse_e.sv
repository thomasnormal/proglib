module packed_cell_slice_refuse_e #(parameter int BASE = 4, parameter int CELLS = 2) (
    input logic [3:0] data,
    output logic [1:0] hi, lo, missing_cell
);
  logic [BASE+3:BASE] descending [0:CELLS-1];
  logic [BASE-2:BASE+1] ascending [0:CELLS-1];
  assign descending[0] = data;
  assign ascending[1] = data;
  assign hi = descending[0][BASE+3:BASE+2];
  assign lo = ascending[1][BASE:BASE+1];
  assign missing_cell = ascending[CELLS][BASE-1:BASE];
endmodule
