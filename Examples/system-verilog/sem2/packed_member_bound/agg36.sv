module agg36 #(parameter int N=2) (input logic [3:0] a,input logic idx,output logic [3:0] y);
  localparam int K=N;
  typedef struct packed {logic [3:0] v;} item_t;
  typedef struct packed {item_t [N-1:0] items;} entry_t; struct {entry_t entry;} s;
  always_latch if(idx) s.entry.items[1].v=a;
  assign y=s.entry.items[1].v;
endmodule
