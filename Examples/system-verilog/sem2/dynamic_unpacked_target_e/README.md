# Dynamic unpacked-array assignment target

This fixture covers `cells[index] = value` in an `always_comb` process for a fixed unpacked array. The extractor retains the source-shaped combinational process and its fixed-cell target route. IEEE 1800-2023 §7.4.6 defines an invalid index as selecting no element, and §11.5.1 defines the indexed assignment target. The x-index row therefore leaves the initialized cells unchanged.
