/*
:name: escaped_identifier_storage
:description: IEEE 1800-2023 Section 3.13 -- escaped identifiers retain
  distinct storage from an unpacked-array element with the same printed name.
:tags: 3.13
:type: simulation
// Expected transcript includes: A=0a B=05.
*/
module escaped_identifier_storage;
  logic [7:0] v [0:1];
  logic [7:0] \v[1] ;
  initial begin
    v[1] = 8'h0a;
    \v[1]  = 8'h05;
    $display("A=%h B=%h", v[1], \v[1] );
    $finish;
  end
endmodule
