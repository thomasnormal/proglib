module selfcheck_aggregate_member_refuse;
  typedef struct packed { logic [3:0] x; logic [3:0] y; } in_t;
  typedef struct { in_t f; int g; } out_t;
  out_t s;
  initial begin
    s.f = 8'h3c;
    s.g = 7;
    $display("x=%h y=%h g=%0d", s.f.x, s.f.y, s.g);
    $finish;
  end
endmodule
