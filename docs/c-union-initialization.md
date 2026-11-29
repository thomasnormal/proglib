# C union initialization and representation contract

C union member access follows the parser-owned object representation. The
interpreter does not keep an active-member flag. C permits reading a different
member through the union object and reinterprets the stored bytes under
C23 §6.5.2.3 and its footnote.

A store into one member uses the ordinary memory store path. C23 §6.2.6.1p7
makes bytes outside the stored member's representation unspecified, and
§6.2.6.1p6 leaves padding bytes unspecified. The implementation marks those
ranges as `CByte.indet`. A later typed read that touches an indeterminate byte
uses the existing representation refusal. This is keyed by object provenance
and byte offsets, so member syntax, pointer access, compound assignment, and
increment paths share the same representation rule as they converge on the
memory bytes. A direct member store with incomplete layout evidence refuses
loudly. Pointer stores whose containing union range cannot be established stay
conservative and are open for the byte-layout follow-up.

Default and designated initialization write through the same typed store path.
The first named member rule and empty/static initialization paragraph numbers
are unverified against the N3220 text on this host. The implementation keeps
Clang's parser-selected initializer shape and applies the same byte-state rule
after the selected member is initialized. Overridden initializer evaluation
remains a refusal boundary until the parser envelope retains the syntactic
initializer list and its unspecified evaluation choice.

The common initial sequence rule in C23 §6.5.2.3p6 and overlapping assignment
in §6.5.16.1p3 remain explicit follow-up cases. Partial overlap is undefined
behaviour and must become a dedicated UB refusal before the union family is
complete.

Pinned differential coverage includes defined same-representation reads,
designated and default initialization, and a partial-member store whose
unspecified bytes now refuse. The local anonymous union row remains MATCH.
