// Clean-room reproducer (loader / extractor loudness).  Area: extractors/sv/extract.py, the
// single-file conversion of a plain `always @(posedge <expr>)` (the `"expr" in
// event_process["events"][0]` test after `_single_event_process`).
// MEASURED 2026-12-05 (public master c068ed7158f64bc537eff9c17b681cd0dc5360d7,
// pyslang 11.0.0): the ordinary envelope refuses the event as
// "SignalEventControl:clock", while the symbolic envelope retains
// {"kind": "AlwaysEvent", "events": [{"edge": "posedge", "signal": "b.clk"}]}.
// Neither path emits ExtractorInternal:KeyError. The ordinary loader then names
// the remaining interface-instance boundary.
// Admissible output (IEEE 1800-2023 9.4.2, 25.3): [["n=1"]]
interface bus_if(input logic clk);
  logic v;
endinterface
module m;
  logic clk = 1'b0;
  int n = 0;
  bus_if b(clk);
  always @(posedge b.clk) n = n + 1;
  initial begin
    #1 clk = 1'b1;
    #1 $display("n=%0d", n);
    $finish;
  end
endmodule
