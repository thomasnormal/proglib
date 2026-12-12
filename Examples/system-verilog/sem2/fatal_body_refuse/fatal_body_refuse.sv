module fatal_body_refuse;
  initial begin
    $fatal(1, "FATAL");
  end
endmodule
