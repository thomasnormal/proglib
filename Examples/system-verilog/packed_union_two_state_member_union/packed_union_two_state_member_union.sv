/*
:name: packed_union_two_state_member_union
:description: §7.3.1 — a packed union's two-state member reads zero from x storage
:tags: 7.3.1 6.3.1 packed-union two-state
:type: simulation
*/
module top;
  union packed {
    logic [7:0] four_state;
    bit [7:0] two_state;
  } value;
  logic [7:0] observed;
  initial begin
    value.four_state = 8'bxxxx_xxxx;
    observed = value.two_state;
    if (observed === 8'b0000_0000)
      $display("PASS");
    else
      $display("FAIL observed=%b", observed);
    $finish;
  end
endmodule
