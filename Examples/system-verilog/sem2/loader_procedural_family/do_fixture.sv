module do_fixture(output logic y);
  initial begin
    do
      y = 1'b1;
    while (1'b0);
  end
endmodule
