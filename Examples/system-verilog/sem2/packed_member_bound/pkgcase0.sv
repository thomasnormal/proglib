package bank0;
    localparam int N=2;
    localparam int K=2;
    typedef struct packed {logic [3:0] v;} item_t;
    typedef struct {item_t [N-1:0] items;} bank_t;
    typedef bank_t bank_alias;
endpackage
module pkgcase0 #(parameter int N=2)(input logic [3:0] a,input logic idx,output logic [3:0] y);
    localparam int K=N;
    bank0::bank_t s;
    always_latch if(idx) s.items[1].v=a;
    assign y=s.items[1].v;
endmodule
