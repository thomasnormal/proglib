// Clean-room reproduction of the canonical E implicit-event re-trigger wall.
module implicit_event_retrigger(input logic a, output logic y);
  logic t;
  always @* begin
    t = a;
    y = t;
  end
endmodule
