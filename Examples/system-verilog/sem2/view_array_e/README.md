# Unpacked net views

This neutral fixture exercises a fixed unpacked array of nets whose elements are
continuous views of a packed vector. The top uses a nested generate loop and a
one-level child instance. Each row runs through a low-high-low clock cycle before
reading both constant indices, a run-time unknown index, and a known out-of-range
index. IEEE 1800-2023 §§6.5,
7.4.6, 9.4.2, 10.3.2 and 27.4 require these elements to have ordinary net
semantics and no memory storage.

The loader keeps generated net elements as scalar declarations. The shared
`netArrayElemTarget?` normalization converts a constant source-shaped unpacked
select to that scalar net before the legacy continuous-assignment settler
dispatches it. This is a general declaration-based rule and does not recognize
this fixture's names or generate shape.
