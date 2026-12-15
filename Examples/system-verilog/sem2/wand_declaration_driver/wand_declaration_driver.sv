// A literal wand declaration assignment keeps wired-AND resolution.
module wand_declaration_driver;
  wand bus = 1'b0;
  initial begin
    #1 $display("WAND=%b", bus);
    $finish;
  end
endmodule
