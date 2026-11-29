# Genvar-indexed unpacked chain

These fixtures exercise a continuous-assignment chain through a fixed unpacked
array whose element selects are indexed by a generate `genvar`. The extractor
keeps the Slang element-select nodes and the canonical E instantiator binds the
indices at each generated point under IEEE 1800-2023 §§7.4 and 27.4. The old
default-point cell lowering refused this source shape.
