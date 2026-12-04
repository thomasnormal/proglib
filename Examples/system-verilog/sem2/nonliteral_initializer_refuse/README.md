# Signal-dependent static initializer refusal

This fixture isolates a module declaration initializer that reads an input
signal. IEEE 1800-2023 §§4.2, 4.7, and 6.8 place that write in time-zero
procedural scheduling. Canonical E does not model that ordering, so the
ordinary route refuses the retained initializer by name instead of producing
an answer from the wrong initial state.
