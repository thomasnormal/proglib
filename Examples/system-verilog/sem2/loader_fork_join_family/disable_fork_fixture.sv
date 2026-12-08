module disable_fork_fixture(output logic y);
  initial begin
    fork
      y = 1'b1;
    join_none
    disable fork;
  end
endmodule
