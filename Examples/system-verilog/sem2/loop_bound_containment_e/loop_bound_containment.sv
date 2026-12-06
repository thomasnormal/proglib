module loop_bound_containment #(parameter int MODE = 0, parameter [7:0] P = 8'd200) (output logic [31:0] q);
  always_comb begin
    q = 32'd0;
    if (MODE == 0) begin
      for (int i = 0; i < 8'd100 / (8'd200 + 8'd100); i++) q = q + 32'd1;
    end else if (MODE == 1) begin
      for (int i = 0; i < 8'd100 % (8'd200 + 8'd100); i++) q = q + 32'd1;
    end else if (MODE == 2) begin
      for (int i = 0; i < 8'd250 + 8'd10; i++) q = q + 32'd1;
    end else if (MODE == 3) begin
      for (int i = 0; i < 4'd15 * 4'd3; i++) q = q + 32'd1;
    end else if (MODE == 4) begin
      for (int i = 0; i < P + 8'd100; i++) q = q + 32'd1;
    end else if (MODE == 5) begin
      for (int i = 0; i < 8'd200 + 8'd100; i++) q = q + 32'd1;
    end else if (MODE == 6) begin
      for (int i = 0; i < 8'd255 + 8'd1; i++) q = q + 32'd1;
    end else begin
      for (int i = 0; i < 8'd100 / (8'd200 + 8'd100); i++) q = q + 32'd1;
    end
  end
endmodule
