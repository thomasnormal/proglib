module probe #(parameter int unsigned N=2)(input logic [3:0] a,input logic en,output logic [3:0] y);
  typedef struct packed {logic [3:0] v;} unit_t;
  struct {unit_t [N-1:0] items;} s;
  always_latch if (en) s.items[1].v=a;
  assign y=s.items[1].v;
endmodule
