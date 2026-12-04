/*
:name: packed_select_bounds
:description: IEEE 1800-2023 Section 11.5.1 -- ascending packed ranges
  retain their declared order and an out-of-range packed element reads x.
:tags: 11.5.1
:type: simulation
// Expected transcript includes: ASC=1010 OOB=x.
*/
module packed_select_bounds;
  logic [0:3] value;
  initial begin
    value = 4'b1010;
    $display("ASC=%b OOB=%b", value[0:3], value[4]);
    $finish;
  end
endmodule
