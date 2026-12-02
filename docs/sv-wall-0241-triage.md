# Wall-family triage at public master 0241bfaa

This table records the first blocking family for the 86-module census. The
receipts are the public-safe clean-room measurements under
`/var/tmp/thomas-ahle/fleet2/audits/walls-public/on-0241bfaa/`. A family marked
as waiting has an owner or audit already in progress. No REAL-BLOCKS increase
is claimed by this census.

| order | family and measured count | owner and status | next action |
|---:|---|---|---|
| 1 | unbound parameter, 15 | ls-sv3 loader, active | Reproduce the remaining legal parameter shapes, starting with `unbound_parameter.sv`, and repair binding on the ordinary canonical-E route. Preserve typed width and signedness and add rows before landing. |
| 2 | explicit conversion, 21, plus 2 initial-state cases | ls-sv semantics cast work, audit elsewhere | Wait for the fourth-round cast landing and its conservativity audit. |
| 3 | time-zero ordering, 17 | scheduler work, audit elsewhere | Wait for the schedule fix and its startup-order proof. |
| 4 | pre-emptive scheduling, 2 | scheduler work, audit elsewhere | Wait for the schedule fix. |
| 5 | multiple write, 3 | scheduler/preemption work, audit elsewhere | Keep the named race refusal until the relational scheduling audit lands. |
| 6 | unbased literal, 3 | ls-sv constant evaluator | Queue a parser-native constant-expression repair after the unbound-parameter family. |
| 7 | invalid default, 1 | ls-sv constant evaluator | Queue the package/aggregate default-expression case after the unbound-parameter family. |
| 8 | constant reduction, 1 | ls-sv constant evaluator | Queue width-dependent reduction evaluation with four-state rows. |
| 9 | constant-function declaration, 1 | ls-sv constant evaluator | Queue local declaration support in constant functions under §§10.4 and 13.4. |
| 10 | generate parameter, 1 | ls-sv generate/parameter semantics | Queue package-parameter binding in generate guards after the constant evaluator cases. |
| 11 | initial explicit conversion, 1 | ls-sv initial-state semantics | Queue after the cast audit, preserving source-shaped initial expressions. |
| 12 | initial part-select base, 1 | ls-sv initial-state semantics | Queue after initial-expression support is extended, with §11.5.1 rows. |
| 13 | int32 range, 1 | ls-sv parameter evaluator | Retain as a named loud boundary until the exact-range design decision is audited. |
| 14 | int32 boundary loop, 1 | ls-sv parameter/loop evaluator | Retain the named refusal until the exact 32-bit loop-boundary relation is proved. |
| 15 | frontend division, 1 | ls-sv ingestion/constant evaluator | Queue a legal division-expression repair with §11.4.3 differential rows. |
| 16 | child-instance ports, 2 | ls-sv hierarchy semantics | Queue hierarchy port metadata after the storage-route dependency is clear. |
| 17 | unknown child module, 2 | ls-sv hierarchy/diagnostic boundary | Keep the named unknown-module refusal for an unresolved child; the receipt's source closure must be checked before admission. |

The next loader item is the unbound-parameter family. The cast, scheduler,
and preemption families are explicitly excluded from this lane's implementation
queue while their audits are active. The remaining constant-expression,
initial-state, generate, and hierarchy families belong to the general
SystemVerilog semantics owner unless a later inbox item routes a local loader
wall here.
