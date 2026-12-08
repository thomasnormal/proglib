module fopen_fixture(output logic y);
  integer fd;
  initial begin
    fd = $fopen("x");
    y = 1'b1;
  end
endmodule
