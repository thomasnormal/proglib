module initial_fatal_fixture;
  initial begin
    $fatal(1, "bad");
  end
endmodule
