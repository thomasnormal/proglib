# C++ friend declaration wall, 2026-12-06

The source-derived C++23 battery covers a friend function, a friend class,
and a template friend definition. Clang 21.1.8 agrees at O0, O2, and
ASan+UBSan for every row. The shared front door loudly refuses each row at
its parser or construction boundary.

This family prices friend declaration handling separately from templates,
calls, and construction semantics. No C++ semantic definition changed and no
oracle result beyond native agreement and the loud front-door refusals is
claimed.
