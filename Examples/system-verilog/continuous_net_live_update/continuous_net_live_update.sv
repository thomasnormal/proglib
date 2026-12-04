/*
:name: continuous_net_live_update
:description: IEEE 1800-2023 Section 10.3 -- a continuous net assignment
  follows a later procedural write to its source.
:tags: 10.3
:type: simulation
*/
module continuous_net_live_update;
  logic [1:0] source;
  wire [1:0] driven;
  assign driven = source;
  initial begin
    #1 $display("BEFORE=%b", driven);
    source = 2'd3;
    #1 $display("AFTER=%0d", driven);
    $finish;
  end
endmodule
