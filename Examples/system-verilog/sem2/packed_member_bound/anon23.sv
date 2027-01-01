module anon23 #(parameter int N=2)(input logic [3:0] a,input logic idx,output logic [3:0] y);
  localparam int K=N;
  typedef struct packed {logic [N+1:0] pad; logic [3:0] v;} leaf_t;
  struct {leaf_t [N-1:0] items;} s;
  always_latch if(idx) s.items[1].v=a;
  assign y=s.items[1].v;
endmodule
