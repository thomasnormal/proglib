module repro_inside_forms(input logic [1:0] state, output logic y);
  localparam logic [1:0] IDLE=2'd0, RUN=2'd1, DONE=2'd2;
  assign y = state inside {IDLE, RUN};
endmodule
