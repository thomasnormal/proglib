# C union initialization contract

The C tier records the active member of each union subobject in the execution
memory. A record is keyed by the allocation provenance, the byte offset of the
union subobject, and Clang's parser declaration identity. Field spelling is
used only as the selected member payload. This keeps two nested or anonymous
unions distinct without reconstructing identity from source text.

## Initialization

C23 N3220 §6.7.11p6 selects the first named member when a union initializer
has no designator. A designator names the selected member. The implementation
handles both forms from Clang's `InitListExpr.field` payload and records the
selection after the member initializer succeeds. An empty initializer follows
§6.7.11p2 and selects the first member through the same zero-initialization
path. Static storage without an initializer follows §6.7.11p11. Its bytes are
zero-initialized and its first named member is recorded as active.

Direct assignment to a union member updates the same active-member record
after the value store. Reassigning a union subobject replaces its previous
selection. The state survives address-placement renaming because it is keyed
by provenance and offset, not a concrete address.

## Reads and refusals

C23 §6.5.2.3p3 permits a union member access, but a read through a member
other than the last stored member depends on the object's representation. The
tier therefore refuses `inactive union member read requires representation
choice` until the PNVI-ae byte-representation item models that choice. A read
before any member has been initialized or stored refuses
`union member read has no active member`.

The active member itself is read through the ordinary typed memory operation.
This keeps initialization, assignment, effective-type checks, and scalar or
aggregate loads on one semantics path. The contract does not model pointer or
integer punning, padding bytes, or representation recovery.

Differential rows in `harness/c_cases.json` cover designated, first-member,
empty, static-zero, inactive-read, and uninitialized-read cases against the
pinned Clang 21.1.8 oracle.
