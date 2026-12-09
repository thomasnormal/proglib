# Live address-label wall price

The next ranked C1 wall is the GNU address-label extension in
`20040302-1.c`, SHA-256
`7c160745cda07c5f1640a6bfbb2ed29dd5be9c3264e4fa1fbc562257f77e2578`.
Clang 21.1.8 and GCC run the unchanged source at C23/C2x `-O0` and `-O2`
with exit status zero. The source uses `&&label` and an indirect `goto`, which
the strict C profile refuses as `AddrLabelExpr`.

This is GNU control-flow syntax rather than an ISO C23 construct. Its behavior
depends on compiler-generated code labels, function lifetime, and indirect
branch representation. Native success does not establish a portable C value.
The parser-native envelope retains the node, and the evaluator refuses it
explicitly. No semantic change or survey flip is claimed.
