// Clean-room reproducer (loader / extractor loudness).  Area: extractors/sv/extract.py, the
// single-file conversion of a plain `always @(posedge <expr>)` (the `"expr" in
// event_process["events"][0]` test after `_single_event_process`).
// MEASURED 2026-12-03 (library master 33abd123a, pyslang 11.0.0): the envelope carries
// {"kind": "Unsupported", "sv_kind": "ExtractorInternal:KeyError", "text": "'events'"} for the
// always process: `_single_event_process` returned a dict without an "events" key (an
// Unsupported node) and the caller indexes it.  The refusal is loud but names an internal
// error instead of the construct (an event control on an interface member), so wall rankings
// count it under the wrong name.  Expected: the refusal names the construct, e.g.
// "SignalEventControl:clock" or the hierarchical/interface reference.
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
