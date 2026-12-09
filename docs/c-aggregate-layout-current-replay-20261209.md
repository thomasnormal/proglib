# Current aggregate/layout replay

This receipt was run from public master `7fb82fe5c8dd60ea86a7bc2b332ac68c206312e2`
on 2026-12-09. It is a replay of unchanged sources through the approved Clang
21.1.8 AST extractor and the current `c-torture-run` executable. It adds no
semantic arm and claims no survey flip.

| source | envelope sha256 | model result |
| --- | --- | ---: |
| `harness/c_audit_battery/audit8/xp10_same_tag_two_scopes.c` | `510791b06861a919d5f7780c0228551887f118f786bcd88c07f6cbcb826148bf` | 28 |
| `harness/c_audit_battery/audit8/xp11_macro_two_structs.c` | `47d6e3821eefd2166f5bb5bbe6135a9ef2951bc8bbf60686de76601a1689e229` | 88 |
| `harness/c_audit_battery/audit8/xr01_struct_array.c` | `5a85d9ba8f00611f6100fe82eec332d71dca3e48611bd81864b9532c82ba6660` | 34 |
| `harness/c_audit_battery/audit8/xr02_struct_ptr_arith.c` | `caf40c51a36281ee6caca12e8e1f82bb3f5337651379de9fe5ed82a170f91ec8` | 5 |
| `harness/c_audit_battery/audit8/xr05_member_array_ptr.c` | `e2d89717354476674d893c7c8a81a2a862572172ca9861381c03f5cbf0f15f10` | 3 |
| `harness/c_audit_battery/audit8/xr07_union_array.c` | `fc3d077d0f16b58642a3936313eaeb82d9589d1de6cd03805c1c2d6bb371cf57` | 7 |
| `harness/c_audit_battery/audit8/xs11_static_struct_counter.c` | `54b05d527bfcbc3428f92da04c081d80f37f91a81381be2c6bf56de659838f07` | 6 |

The current-tip `c-torture-run` build was completed through the 24 GiB cgroup
gate with 42 jobs. Record-layout determinism self-test passed with the pinned
record-layout plugin. The five registered rows in
`docs/c-aggregate-layout-route-20261209.md` have independent Clang and GCC
O0/O2 and Clang ASan/UBSan oracle evidence. All seven current replay results
match their source comments and the pinned native exits.

The replay confirms that these aggregate/layout cases are already admitted. The
next semantic item must therefore be selected from a genuinely refused,
parser-native type-layout wall in a refreshed pinned-corpus run.
