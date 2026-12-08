module fork_join_any_fixture(output logic y);
  initial begin
    fork
      y = 1'b1;
    join_any
  end
endmodule
