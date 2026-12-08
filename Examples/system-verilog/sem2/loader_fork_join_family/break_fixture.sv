module break_fixture(output logic y);
  initial begin
    forever begin
      y = 1'b1;
      break;
    end
  end
endmodule
