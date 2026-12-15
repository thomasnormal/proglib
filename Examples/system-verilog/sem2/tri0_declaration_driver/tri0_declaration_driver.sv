// A known literal tri0 driver overrides its implicit pull-down.
module tri0_declaration_driver;
  tri0 bus = 1'b1;
  initial begin
    #1 $display("TRI0=%b", bus);
    $finish;
  end
endmodule
