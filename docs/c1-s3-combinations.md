# C1-S3 declarator-bound combination table

This table is the rule-first gate for the parser-native C1-S3 slice. The
semantic cases follow C17 6.7.6.2p2, which evaluates a size expression at the
declarator that writes the variably modified type, and C17 6.8p3, which fixes
the evaluation point of a declaration. A later `sizeof` uses the stored type
state. C17 6.5.3.4 supplies the separate scalar object and pointed-to-object
sizes. A pointer-to-VLA `sizeof` case is admitted only when the complete extent
and scalar element size are both available. Otherwise the route refuses before
model evaluation.

| writer context | later reader | operand/type shape | side effect relation | expected route |
| --- | --- | --- | --- | --- |
| one block declarator | no later reader | scalar VLA bound | none | evaluate once and store |
| one block declarator | later `sizeof` object | VLA object | bound unchanged | read stored extent |
| one block declarator | later `typeof`/typedef use | VLA-derived type | bound unchanged | read stored extent |
| two declarators in one definition | second bound reads first writer | parameter or object bounds | dependent | refuse unspecified order |
| two declarators in one definition | independent bounds | parameter or object bounds | disjoint reads/writes | admit either order |
| two function declarations | next function's bound | parameter bounds | no shared evaluation sequence | keep scopes separate |
| prototype declaration | later pointer definition | prototype array bounds | type description only | do not add to definition conflict set |
| VLA pointer dereference | `sizeof *p` | scalar pointed-to object | parser scalar size present | use scalar operand size |
| pointer-to-VLA dereference | `sizeof *p` / `sizeof **p` | complete VLA pointee | extent and element size present | compute exact byte sizes |
| zero or negative extent | any VLA reader | non-positive bound | C17 undefined bound | loud refusal |

Every row in `harness/c_audit_battery/audit6/s3_cleanroom/` is a source-derived
instance of one of these combinations. Native Clang 21.1.8 and GCC 15.3.0
runs are the oracle rows. The model result is recorded separately, including
existing unsupported-tier refusals.
