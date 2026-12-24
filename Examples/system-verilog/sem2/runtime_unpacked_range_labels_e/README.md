# Runtime unpacked-array label resolution

This fixture covers runtime reads and writes on one-rank fixed unpacked arrays with ascending and descending declared labels. It exercises signed and unsigned indices, in-range and out-of-range values, and x indices for `[-2:1]`, `[1:-2]`, `[3:0]`, `[0:3]`, and `[2:5]`. IEEE 1800-2023 §§7.4.6 and 11.5.1 define the index as a declared label. Invalid and unknown indices have no write effect and return x on reads.
