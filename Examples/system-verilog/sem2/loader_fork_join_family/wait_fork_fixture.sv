module wait_fork_fixture(output logic y);
  initial begin
    fork
      y = 1'b1;
    join_none
    wait fork;
  end
endmodule
