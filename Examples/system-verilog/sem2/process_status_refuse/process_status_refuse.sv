module process_status_refuse(output logic [1:0] q);
  process p;
  initial begin
    p = process::self();
    q = p.status;
  end
endmodule
