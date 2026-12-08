module event_fixture(output logic y);
  event e;
  initial begin
    -> e;
    y = 1'b1;
  end
endmodule
