module fork_join_fixture(output logic y);
  initial begin
    fork
      y = 1'b1;
    join
  end
endmodule
