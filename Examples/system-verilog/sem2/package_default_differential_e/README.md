# Package/default-parameter differential

The package constant `BASE` is immutable at 3. Each child instance evaluates
the source-shaped default `W = BASE + OFFSET` in its own parameter environment.
The two siblings therefore have widths 3 and 5 while sharing the same package
binding. The receipt covers known, x, and z values against canonical E, Icarus
Verilog 13.0, and Xcelium 24.03-s004.

The family design is [docs/sv-package-default-constant-differential.md](../../../docs/sv-package-default-constant-differential.md).
