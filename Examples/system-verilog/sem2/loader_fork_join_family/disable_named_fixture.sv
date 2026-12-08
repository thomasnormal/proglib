module disable_named_fixture(output logic y);
  initial begin : worker
    y = 1'b1;
    disable worker;
  end
endmodule
