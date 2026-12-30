# Constant generate-for steps

This fixture exercises IEEE 1800-2023 §27.4 with `+=4`, `-=3`, `*=2`, a
signed parameter step, and an unsigned parameter step.  The semantic route
keeps the assignment expression source-shaped and evaluates it with the
current genvar value.  A zero-movement step remains a named refusal.
