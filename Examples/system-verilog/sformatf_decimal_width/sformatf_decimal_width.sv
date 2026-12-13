/*
:name: sformatf_decimal_width
:description: §21.2.1.2 — decimal `$sformatf` preserves the operand field width for string replay
:tags: 21.2.1.2,21.3.3
:type: simulation
*/
module format_width_probe;
  string text;
  initial begin
    text = $sformatf("%d", 8'd7);
    $display("<%s>", text);
    text = $sformatf("%0d", 8'd7);
    $display("<%s>", text);
    text = $sformatf("%d", 8'shF9);
    $display("<%s>", text);
    text = $sformatf("%0d", 8'shF9);
    $display("<%s>", text);
    $finish;
  end
endmodule
