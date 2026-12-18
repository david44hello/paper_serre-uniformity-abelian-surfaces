# Kernel axiom audit

Lean reported dependencies for 28 distinct declarations in 28 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 13.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SerreUniformity.cor_4_5_bound` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `SerreUniformity.cor_4_5_card` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `SerreUniformity.cor_A_prime_deduction` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `SerreUniformity.lem_2_7_case_5` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `SerreUniformity.lem_2_7_case_A` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `SerreUniformity.lem_2_7_central_reduction` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `SerreUniformity.lem_3_1_degree` | 11 | `propext` |
| `SerreUniformity.lem_3_2_degree` | 13 | `propext` |
| `SerreUniformity.lem_3_2_graph` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `SerreUniformity.lem_4_3_rank_two` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `SerreUniformity.lem_4_4_adjoint` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `SerreUniformity.lem_4_4_charpoly` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `SerreUniformity.lem_4_4_lowering` | 31 | `Quot.sound`, `propext` |
| `SerreUniformity.lem_4_4_triple` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `SerreUniformity.lem_7_1_commutant` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `SerreUniformity.lem_7_1_kernel_projection` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `SerreUniformity.sym3_mul` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `SerreUniformity.thm_4_1_core` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `SerreUniformity.thm_4_1_exponent_list` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `SerreUniformity.thm_4_1_exponents` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `SerreUniformity.thm_4_1_image` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `SerreUniformity.thm_4_1_integrality` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `SerreUniformity.thm_4_1_laurent` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `SerreUniformity.thm_4_1_normalizer` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `SerreUniformity.thm_4_1_sym3_smith` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `SerreUniformity.thm_4_1_transport` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `SerreUniformity.thm_4_1_transport_consistent` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `SerreUniformity.thm_A_deduction` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
