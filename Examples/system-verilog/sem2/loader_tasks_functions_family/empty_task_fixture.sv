module empty_task_fixture(output logic y);
  task empty_task;
    begin end
  endtask
  initial begin
    empty_task;
    y = 1'b0;
  end
endmodule
