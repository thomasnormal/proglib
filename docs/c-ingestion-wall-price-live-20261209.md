# Live C ingestion wall price

The pinned C1 survey has two `not-ingested` rows. Clang 21.1.8 accepts both
sources and emits an AST, but envelope validation rejects a parser node whose
location has no natural-number line after macro/include expansion.

| source | sha256 | boundary |
| --- | --- | --- |
| `20040705-1.c` | `01159407b359f0de8ae49f5ea25067f8262864cece011024a8e2d7f6c2f303f3` | `VarDecl` span line missing in macro-included record |
| `20040705-2.c` | `0e04a163f2f03d1fc934f5fb5d76cc033dfa118211da913bb5c959d12e795b52` | same parser-location boundary |

Both files define `FIELDS1` or `FIELDS2` and include the unchanged
`20040629-1.c` source. The pinned parser accepts the preprocessed translation
unit. Its JSON gives macro-generated declarations offsets and columns but no
`line` in the relevant `loc`/range object. The extractor's sticky location
logic cannot synthesize a source line from the include expansion without
inventing provenance, so ingestion refuses with `span: field 'line': Natural
number expected`.

This is an ingestion wall, not a semantic refusal or a native mismatch. A
future fix must retain Clang's parser identity and represent an absent line
explicitly or carry the parser's include/spelling location as a separate field.
It must not guess a line from source text or silently drop the declaration.
No semantic change or survey flip is claimed.
