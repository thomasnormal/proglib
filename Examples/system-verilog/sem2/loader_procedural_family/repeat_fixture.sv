module repeat_fixture(output logic y);
  initial begin
    repeat (2) begin
      y = 1'b1;
    end
  end
endmodule
