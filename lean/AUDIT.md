# Kernel axiom audit

Lean reported dependencies for 15 distinct declarations in 15 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `CatZeroRigidity.cor_2_5_centralizer_chain` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `CatZeroRigidity.cor_2_5_centralizer_convexCocompact` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `CatZeroRigidity.cor_2_5_part2_and_3` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `CatZeroRigidity.theorem_1_1_part1` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `CatZeroRigidity.theorem_1_1_part2` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `CatZeroRigidity.theorem_1_2_part1` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `CatZeroRigidity.theorem_1_2_part1_cocompact_flatRank` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `CatZeroRigidity.theorem_1_2_part2` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `CatZeroRigidity.theorem_1_2_part2_cocompact_flatRank` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `CatZeroRigidity.theorem_1_3_part1` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `CatZeroRigidity.theorem_1_3_part3a` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `CatZeroRigidity.theorem_1_3_part3b` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `CatZeroRigidity.theorem_1_3_part3c` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `CatZeroRigidity.theorem_1_3_part3d_and_prop_4_5` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `CatZeroRigidity.theorem_1_3_parts2_and_3` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
