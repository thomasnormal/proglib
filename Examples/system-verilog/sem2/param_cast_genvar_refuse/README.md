# Parameter-dependent explicit cast width

The explicit size cast `CW'(unsigned'(k))` has a width that changes with the
parameter `D`. IEEE 1800-2023 §6.24.1 requires the operand to be resized at the
instantiated width. The envelope retains the source-shaped parameter width and
the generate variable, so E applies the cast separately at each `D` point
instead of freezing the default-point width.
