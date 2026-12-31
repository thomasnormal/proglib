/*
:name: sscanf_empty_eof
:description: IEEE 1800-2023 Section 21.3.4.3 -- empty input before
  the first $sscanf conversion returns EOF and leaves the destination alone.
:tags: 21.3.4.3
:type: simulation
*/
module sscanf_empty_eof;
  int result;
  int destination;
  initial begin
    destination = 123;
    result = $sscanf("", "%d", destination);
    $display("sscanf-empty-eof result=%0d destination=%0d", result, destination);
    $finish;
  end
endmodule
