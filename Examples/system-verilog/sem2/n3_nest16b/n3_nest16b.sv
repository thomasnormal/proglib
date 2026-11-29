// W1: nested member chain a[0].inr.x into a 16-element packed array with elements 6 and 7 left undriven: the
// flattened bit offsets 7:6 are valid element labels, so a misreading writes elements 7..6 instead of bits 7:6
module n3_nest16b (input logic [3:0] d, output logic [127:0] o);
  typedef struct packed { logic [1:0] x; logic [1:0] y; } in_t;
  typedef struct packed { in_t inr; logic [3:0] lo; } e_t;
  e_t [15:0] a;
  assign a[0].inr.x = d[1:0];
  assign a[15] = 8'hA5;
  assign a[1] = {d, ~d};
  assign o = a;
endmodule
