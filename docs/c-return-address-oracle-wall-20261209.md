# `__builtin_return_address` oracle wall

The next live dynamic row is `20010122-1.c`, SHA-256
`4210cf56b3c94ef460267f46d90d50035f8925bf925a60ee015024c4403ae9f1`.
The source uses GCC's `__builtin_return_address`, `alloca`, frame-pointer
requirements, and `noclone` attributes. The approved extractor reaches a
parser-native envelope, but the pinned native invocation has no usable oracle
result because the external `alloca` declaration fails at link time in the
pinned environment. The row is therefore `ORACLE`, not `MATCH`, `REFUSE`, or
`DIVERGE`.

`__builtin_return_address` is a compiler extension whose result depends on call
frames and target ABI details. C23 has no corresponding language operation. The
strict profile keeps it outside the semantics until an extension profile pins
its frame and optimization rules. No semantic change or survey flip is claimed.
