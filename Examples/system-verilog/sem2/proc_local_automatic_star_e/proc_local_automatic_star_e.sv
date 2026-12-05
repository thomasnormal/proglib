module proc_local_automatic_star_e (
  input logic [7:0] a,
  output logic [7:0] y
);
  always @* begin
    automatic logic [7:0] t;
    t = a;
    y = t;
  end
endmodule
