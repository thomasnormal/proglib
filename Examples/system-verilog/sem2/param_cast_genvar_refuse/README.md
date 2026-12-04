# Parameter-dependent explicit cast width refusal

The explicit size cast `CW'(unsigned'(k))` has a width that changes with the
parameter `D`. IEEE 1800-2023 §6.24.1 requires the operand to be resized at the
instantiated width. The current envelope records only the default-point width,
so extraction refuses this shape instead of answering with a frozen width.
