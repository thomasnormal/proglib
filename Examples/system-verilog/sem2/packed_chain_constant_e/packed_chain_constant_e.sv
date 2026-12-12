typedef struct packed { logic [1:0][3:0] data; } clean_record_t;
module clean_packed_chain(output logic y);
  clean_record_t r;
  initial begin r = '0; y = r.data[1][2]; end
endmodule
