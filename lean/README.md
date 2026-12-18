# Lean proofs: Serre's Uniformity Question for Abelian Surfaces

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_serre-uniformity-abelian-surfaces).

Lean 4 proves selected algebraic and group-theoretic results of the paper. Abelian varieties and their Galois representations are not in Lean's library; where the paper deduces a result from them, the inputs enter as explicit hypotheses and the deduction is proved. Lean reports only its three standard axioms for every theorem, and there are no custom axioms; each theorem's hypotheses are listed in its statement.

- **Theorem 4.1, the local obstruction to the symmetric cube**, given the Frobenius and Galois equations of Lemma 4.3: for `p > max(7, 2e + 1)` the residual image normalizes no principal `𝔰𝔩₂`. Also the algebraic core of its proof, from the transport of the projector on, and the steps of the printed route (the symmetric-cube exponents and the normalizer of the principal `𝔰𝔩₂`).
- **Theorem A and Corollary A′, the deductions**: in Section 5, the conclusions of Lemma 2.7, Proposition 3.3 and Corollary 4.5 give `Sp₄ ⊆ G`; a group of similitudes containing `Sp₄` with all multipliers is `GSp₄`.
- **Lemma 2.7** (the central reduction, Case A and the quadric case), **Lemmas 3.1 and 3.2** (the degree counts and the graph argument), **Lemma 4.3** (`r = 2`), **Lemma 4.4** (the principal triple, its trace pairings and characteristic polynomials, the lowering relations), **Corollary 4.5** (`|GL₄(𝔽₃)| = 24261120` and the bound), and **Lemma 7.1** (two steps over a semisimple ring).

What is proved, what each result assumes, and the definitions: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 28 distinct declarations across 28 mapped rows (13 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
