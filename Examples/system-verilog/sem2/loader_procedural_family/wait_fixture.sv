module wait_fixture(input logic a, output logic y);
  initial begin
    wait (a);
    y = 1'b1;
  end
endmodule
