# C union initialization and representation contract

C union member access follows the parser-owned object representation. The
interpreter does not keep an active-member flag. C permits reading a different
member through the union object and reinterprets the stored bytes under
C23 §6.5.2.3 and its footnote.

A store into one member uses the ordinary memory store path. C23 §6.2.6.1p7
makes bytes outside the stored member's representation unspecified, and
§6.2.6.1p6 leaves padding bytes unspecified. The implementation marks those
ranges as `CByte.indet`. A later typed read that touches an indeterminate byte
uses the existing representation refusal. Member syntax, nested submember
syntax, array subscripts, compound assignment, increment, pointer stores, and
aggregate copies now converge on this byte-state rule. A pointer store whose
containing union cannot be identified conservatively marks the containing
object when the parser-native object identity proves it is a union.

Default and designated initialization write through the same typed store path.
The first named member rule and empty/static initialization paragraph numbers
are unverified against the N3220 text on this host. The implementation keeps
Clang's parser-selected initializer shape and applies the same byte-state rule
after the selected member is initialized. Overridden initializer evaluation
remains a refusal boundary until the parser envelope retains the syntactic
initializer list and its unspecified evaluation choice.

The common initial sequence rule in C23 §6.5.2.3p6 is admitted for compatible initial members, so a known common prefix can be read through either struct member. Bytes outside the containing union member remain subject to the unspecified-byte rule. Aggregate assignment now checks C23 §6.5.16.1p3. A partial overlap is undefined behaviour and raises the dedicated `overlappingAggregateAssignment` memory fault.

Pinned differential coverage includes defined same-representation reads,
designated and default initialization, common-initial-sequence reads, aggregate
copies through `memcpy`, seven partial-store paths whose unspecified bytes now
refuse, and the local anonymous union row remains MATCH.
