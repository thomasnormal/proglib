module assert_fixture(output logic y);
  initial begin
    assert (1'b0) y = 1'b1;
  end
endmodule
