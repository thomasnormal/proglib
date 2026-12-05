/*
:name: tri_decl_driver
:description: IEEE 1800-2023 Section 10.3.1 -- a tri declaration assignment remains a live continuous driver.
:tags: 6.6.1, 10.3.1
:type: simulation
// Expected transcript: PASS W=1 V=0.
*/
module tri_decl_driver;
  logic [0:0] source = 1'b1;
  tri [0:0] driven = source;

  initial begin
    #1 source = 1'b0;
    #1 if (driven === 1'b0)
      $display("PASS W=1 V=%0d", driven);
    else
      $display("FAIL W=1 V=%0d", driven);
    $finish;
  end
endmodule
