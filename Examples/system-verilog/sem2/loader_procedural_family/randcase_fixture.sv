module randcase_fixture(output logic y);
  initial begin
    randcase
      1: y = 1'b0;
      1: y = 1'b1;
    endcase
  end
endmodule
