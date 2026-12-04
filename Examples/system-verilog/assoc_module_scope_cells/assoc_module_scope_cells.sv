/*
:name: assoc_module_scope_cells
:description: IEEE 1800-2023 Section 7.8 -- observed module-scope
  two-state associative-array cells retain default, write, count and exists semantics.
:tags: 7.8
:type: simulation
// Expected transcript includes: EMPTY=0, DEFAULT=0, COUNT=2 V=42, PASS.
*/
module assoc_module_scope_cells;
  int data[int];
  initial begin
    $display("EMPTY=%0d", data.size());
    if (data[7] != 0) $display("FAIL");
    $display("DEFAULT=%0d", data[7]);
    data[7] = 42;
    data[-2] = 9;
    $display("COUNT=%0d V=%0d", data.num(), data[7]);
    if (data.exists(-2)) $display("PASS");
    $finish;
  end
endmodule
