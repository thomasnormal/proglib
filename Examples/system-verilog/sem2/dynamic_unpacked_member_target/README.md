# Dynamic unpacked-array member target

This clean-room fixture covers blocking and nonblocking writes through a
run-time index followed by a direct member select in both
`value[index+OFF].lo` and `value[index+g].lo`.  IEEE 1800-2017 §§7.2.1, 7.4.5
and 7.4.6 make the index an evaluated expression and leave an unknown or
out-of-range index with no selected element.  The Xcelium rows exercise an
in-range index, both out-of-range directions for each expression, and an
unknown index.
