module continue_fixture(output logic y);
  initial begin
    while (1) begin
      y = 1'b1;
      continue;
    end
  end
endmodule
