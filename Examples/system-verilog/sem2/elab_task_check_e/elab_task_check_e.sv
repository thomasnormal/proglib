module elabcheck #(parameter int unsigned D = 4) (output logic y);
  if (D < 2) begin : g_error
    initial $error("D too small");
  end
  if (D == 3) begin : g_fatal
    initial $fatal(1, "D is forbidden");
  end
  if (D == 5) begin : g_warning
    initial $warning("D is unusual");
  end
  if (D == 6) begin : g_info
    initial $info("D is documented");
  end
  if (D == 7) begin : g_outer
    if (D == 7) begin : g_inner
      initial $error("nested check");
    end
  end
  for (genvar i = 0; i < 2; i++) begin : g_for
    if (D == 8) begin : g_for_check
      initial $error("for check");
    end
  end
  assign y = (D >= 2);
endmodule
