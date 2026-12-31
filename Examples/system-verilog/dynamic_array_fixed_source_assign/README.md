# Dynamic-array assignment from fixed sources

IEEE 1800-2023 §7.6 assigns every element of a fixed unpacked array to a dynamic-array destination and gives the destination the source extent. The source uses both ascending `[0:3]` and descending `[3:0]` declarations on lines 9 and 10. Lines 14–15 perform the assignments. Lines 16–18 check both `size()` values and endpoint elements.

Icarus 13.0 aborts during elaboration on this whole-array assignment (NOT RUN). Xcelium 26.09-s001 prints `PASS`. The loader prints `PASS` after emitting the hidden extent write after each copied cell block.
