module fork_join_none_fixture(output logic y);
  initial begin
    fork
      y = 1'b1;
    join_none
  end
endmodule
