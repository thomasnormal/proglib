// W1 neighbour (procedural): nested member chain inside a packed-array element written by always_ff
module n3_nestff (input logic clk, input logic [3:0] d, output logic [15:0] o);
  typedef struct packed { logic [1:0] x; logic [1:0] y; } in_t;
  typedef struct packed { in_t inr; logic [3:0] lo; } e_t;
  e_t [1:0] a;
  always_ff @(posedge clk) begin
    a[1].inr.x <= d[1:0];
    a[1].inr.y <= d[3:2];
    a[0] <= {~d, d};
  end
  assign o = a;
endmodule
