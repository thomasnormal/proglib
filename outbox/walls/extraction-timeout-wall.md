# Generated-width extraction and admission timeout wall

Date: 2026-12-20

The neutral source `wall_extraction_timeout.sv` is a legal source-shaped
parameterized generate-for pipeline under IEEE 1800-2023 §§6.20 and 27.4. Its
default `N=16000` creates 16,000 generated edge assignments and a 16,000-bit
unpacked-free packed signal path.

The approved Slang extractor completed successfully within the bounded probe.
The ordinary route's `python3 harness/sv/refusal_census.py ordinary` probe did
not complete within 20 seconds. It therefore supplies a current bounded
admission wall, with no ordinary-route value claimed. A repeated bounded probe
also did not produce a canonical admission result.

Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) accepted the unmodified source
and a small clock stimulus, returning `d=1 q=1`. Xcelium 24.03-s004
(`xrun(64) 24.03-s004`) accepted the command far enough to print its tool
version, but the same source and stimulus did not complete within 60 seconds.
No Xcelium runtime row is claimed. The simulator outcomes are therefore not
presented as agreement.

This is a bounded resource wall for the ordinary route and the Xcelium probe,
not a language-semantics refusal. The next implementation step is to preserve
the source-shaped generate structure while making admission scale with the
finite generated design, then rerun the ordinary route and both simulators.
