typedef struct packed { logic [7:0] bits; } index_record_t;
typedef struct packed { logic [7:0] bits; } range_record_t;

module initial_packed_select_e(output logic index_y, output logic [1:0] range_y);
  index_record_t index_record;
  range_record_t range_record;

  initial begin
    index_record.bits[1] = 1'b1;
    range_record.bits[3:0] = 4'b0101;
    index_y = index_record.bits[0];
    range_y = range_record.bits[1:0];
  end
endmodule
