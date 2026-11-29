// W1: three-level member chains only (a[2].m.inr.x, a[2].m.inr.y) inside an ASCENDING [0:2] packed array
module n3_nest3b (input logic [3:0] d, output logic [35:0] o);
  typedef struct packed { logic [1:0] x; logic [1:0] y; } in_t;
  typedef struct packed { in_t inr; logic t; } mid_t;
  typedef struct packed { mid_t m; logic [6:0] lo; } e_t;
  e_t [0:2] a;
  assign a[2].m.inr.x = d[3:2];
  assign a[2].m.inr.y = d[1:0];
  assign a[1] = {d, d, d, 1'b1};
  assign a[0] = 12'hABC;
  assign o = a;
endmodule
