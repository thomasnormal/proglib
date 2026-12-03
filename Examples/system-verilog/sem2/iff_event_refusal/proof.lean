import LeanModels.Sv.Ingest2
namespace Examples.«system-verilog».sem2.iff_event_refusal
open LeanModels.Sv
#guard (Lean.Json.parse r#"{"kind":"AlwaysEvent","events":[{"signal":"clk","edge":"posedge","iff":{"kind":"Ident","name":"en"}}],"body":{"kind":"Empty"}}"# >>= parsePProcess) matches .error _
#guard (Lean.Json.parse r#"{"kind":"AlwaysEvent","events":[{"signal":"rst","edge":"negedge","iff":{"kind":"Ident","name":"en"}}],"body":{"kind":"Empty"}}"# >>= parsePProcess) matches .error _
#guard (Lean.Json.parse r#"{"kind":"AlwaysEvent","events":[{"signal":"clk","edge":"any","iff":{"kind":"Ident","name":"en"}}],"body":{"kind":"Empty"}}"# >>= parsePProcess) matches .error _
end Examples.«system-verilog».sem2.iff_event_refusal
