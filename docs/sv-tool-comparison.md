# How the SystemVerilog tier compares with other tools

*Moved here from the repository README on 2026-12-09; the text is unchanged apart from link paths. It describes the tree as of the dates it mentions.*


Several projects put hardware into a proof assistant. They differ most in **what a finished theorem is
about**: the source text as the language standard defines it, a synthesizer's reading of that source, or a
design that was written inside the prover in the first place. The table was compiled on 2026-12-04 from each
project's public documentation; we have not run the other tools. Corrections are welcome as issues.

| Tool | Checked by | What goes in | What a theorem is about | Who finds the proof |
| --- | --- | --- | --- | --- |
| **proglib** (this library) | Lean 4 kernel | SystemVerilog source, parsed by [Slang](https://github.com/MikePopoloski/slang) | The source as written. Each construct gets its meaning from IEEE 1800: four-valued bits, the scheduler's regions, and every order the standard leaves open. Parameters stay parameters, so one theorem covers every width and depth. | A person or an AI prover writes the statement and the proof. Automatic tactics are optional helpers. |
| [ASIClib](https://github.com/brentius/asiclib) | Lean 4 kernel, with compiled evaluation for SAT certificates | Verilog and SystemVerilog that Yosys elaborates; optionally a gate netlist with Liberty cells | Yosys's word-level netlist of the design at one parameter setting. Two-valued, one step per clock edge; an `x` is a free input bit. | Automatic: SAT and IC3 search, Lean checks the result. Needs no specification for RTL-to-netlist and revision equivalence, reset behaviour, embedded assertions and standard interface rules. |
| [ACL2 VL and SV](https://www.cs.utexas.edu/~moore/acl2/manuals/current/manual/index-seo.php/ACL2____HARDWARE-VERIFICATION) | ACL2 | SystemVerilog, parsed by VL (a parser written in ACL2) | SV's vector-expression model of the elaborated design, with four-valued bits, run for a chosen number of cycles. | Symbolic simulation and bit-blasting inside ACL2, plus rewriting. Used in industry on x86 processor designs. |
| [HOL4 Verilog semantics and Lutsig](https://www.doc.ic.ac.uk/~aloow/papers/cpp2021.pdf) | HOL4 | A subset of Verilog | A formal semantics for that subset, following the Verilog standard, and a compiler from it to FPGA netlists that is itself proved correct. | Interactive proof; the compiler's correctness theorem covers every design it accepts. |
| [Sparkle](https://github.com/Verilean/sparkle) | Lean 4 kernel | Hardware written in Lean with the project's signal library; SystemVerilog is generated from it | The Lean-level design, before code generation. | Interactive proof in Lean. |
| [Kami](https://github.com/mit-plv/kami), [Kôika](https://github.com/mit-plv/koika) | Rocq (Coq) | Rule-based hardware written inside the prover | The embedded design; Kôika's compiler to circuits is proved correct. | Interactive proof. |
| [CktFormalizer](https://arxiv.org/abs/2605.07782), [Rtl2lean](https://arxiv.org/abs/2607.16855), [CircuitProver](https://arxiv.org/abs/2607.27259) (papers) | Lean 4 kernel | A natural-language description (CktFormalizer) or existing RTL (the other two) | A Lean model that the tool generates: a typed hardware description, or an executable state-transition function. | A language model in a loop with Lean, building up a library of reusable lemmas. |
| [SymbiYosys](https://github.com/YosysHQ/sby) | No proof checker: the solver's answer is the result | Verilog and SystemVerilog through Yosys, with assertions | Yosys's netlist. | Automatic: bounded model checking, induction and property-directed reachability. |
| [Aristotle](https://harmonic.fun/) (Harmonic; commercial, closed) | Lean 4 | Verilog and requirements written in English | Not public: the vendor describes proprietary compilers from Verilog into Lean. | Aristotle's own proof search; a property comes back proved, refuted with a counterexample, or unresolved. |

How to read it:

- **A theorem is only as close to the chip as its input.** Tools that start from a synthesizer's netlist prove
  facts about that reading of the source. ASIClib's own case study shows the gap: Yosys silently dropped an
  output connection to a concatenation of unpacked-array elements, and only a separate simulation run exposed
  it. proglib defines the meaning on the parser's tree and trusts no synthesizer, but in exchange it must model
  every construct itself.
- **Push-button and hand-proved tools answer different questions.** Equivalence of two netlists, reset
  convergence and embedded assertions can be decided automatically at one size. "This module computes the
  matrix product for every N" needs a written statement and a proof; that is what this library is for.
- **Languages embedded in a prover verify new designs, not existing RTL.** They avoid the semantics of
  SystemVerilog altogether, which is a strength for new work and no help for a codebase that already exists.
- **What proglib does not do.** It refuses constructs it does not model yet (see the
  [measured SV coverage](sv-coverage.md)), it has no automatic mode that needs no specification, and it
  does not prove RTL equivalent to a gate-level netlist. A gate-netlist tier is possible later, as one more
  language.
