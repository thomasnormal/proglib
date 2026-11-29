// W1: nested packed-struct member chain inside a packed-array element (a[1].inr.x), literal label
module n3_nest (input logic [3:0] d, output logic [15:0] o, output logic [7:0] q);
  typedef struct packed { logic [1:0] x; logic [1:0] y; } in_t;
  typedef struct packed { in_t inr; logic [3:0] lo; } e_t;
  e_t [1:0] a;
  e_t s;
  assign a[1].inr.x = d[1:0];
  assign a[1].inr.y = d[3:2];
  assign a[0] = {~d, d};
  assign s.inr.x = d[3:2];
  assign s.inr.y = d[1:0];
  assign s.lo = 4'h6;
  assign o = a;
  assign q = s;
endmodule
