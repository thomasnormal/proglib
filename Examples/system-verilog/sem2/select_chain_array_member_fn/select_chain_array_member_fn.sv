module ctx_fn(input logic [7:0] source, output logic [1:0] out);
typedef struct packed { logic [3:0] f; logic [3:0] g; } pair_t;
function automatic logic [1:0] pick(input logic [7:0] x);
  pair_t value;
  begin value = x; pick = value.f[3:2]; end
endfunction
assign out = pick(source);
endmodule
