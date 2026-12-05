# C++ destructor wall, 2026-12-05

The source-derived C++23 battery covers user-provided destructor declaration,
member mutation, explicit destructor syntax, and temporary destruction. The
pinned Clang 21.1.8 compiler agrees at O0, O2, and ASan+UBSan for all four
rows. The shared front door refuses each row at the parser boundary with
`user-provided C++ destructor is not converted`.

This family prices destructor declaration and lifetime handling separately from
constructor initialization, temporary materialization, and static storage.
No C++ semantic definition changed and no oracle result beyond native agreement
and the loud front-door refusal is claimed.
