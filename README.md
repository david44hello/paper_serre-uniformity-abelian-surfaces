# Serre's Uniformity Question for Abelian Surfaces

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (First version: December 18, 2026 UTC; This version: December 18, 2026 UTC)  
**Preprint:** [Zenodo (`v3`): 10.5281/zenodo.25388261](https://doi.org/10.5281/zenodo.25388261) · [Zenodo (`v2`): 10.5281/zenodo.25379346](https://doi.org/10.5281/zenodo.25379346) · [Zenodo (`v1`): 10.5281/zenodo.25377722](https://doi.org/10.5281/zenodo.25377722) · [latest version: 10.5281/zenodo.25377721](https://doi.org/10.5281/zenodo.25377721)  
**Lean 4 formalization (`v3`):** https://github.com/david44hello/paper_serre-uniformity-abelian-surfaces/tree/v3/lean

[Read the v3 paper](paper/serre_uniformity_abelian_surfaces_v3.pdf) · [v3 LaTeX source](paper/serre_uniformity_abelian_surfaces_v3.tex)

## Abstract

For every d ≥ 1 we prove that there is a constant B(d) such that, for every number field K of degree at most d and every abelian surface A/K whose geometric endomorphism ring is ℤ, the image of the mod-ℓ Galois representation of A contains Sp₄(𝔽_ℓ) for every prime ℓ > B(d); over ℚ it is all of GSp₄(𝔽_ℓ). This answers in dimension two the analogue of Serre's 1972 uniformity question for elliptic curves. We also bound the adelic index uniformly, for any fixed number of pairwise geometrically non-isogenous such surfaces, and we answer a question of Ghate and Parent on uniformly large images for abelian varieties of GL₂-type. The case of an image in the normalizer of the principal symmetric-cube subgroup is invisible to isogeny methods. We exclude it unconditionally and explicitly, for every abelian surface over a field of degree at most d and every ℓ > 1 + 2d·|GL₄(𝔽₃)|, by an integral Breuil–Kisin argument: a Frobenius normalizing a principal 𝔰𝔩₂ would have elementary divisors in arithmetic progression, which the Hodge type of an abelian surface forbids. The remaining cases follow from height-free bounds for minimal isogeny degrees, which we obtain from Rémond's work, the deduction of Coleman's endomorphism conjecture from the weak Bombieri–Lang conjecture, and the recent proof of the latter. To the extent permitted by Mathlib, the main results are verified in Lean.

## Lean 4 Formalization

To the extent permitted by Mathlib, the main results are verified in [`lean/`](lean/) in Lean 4 (28 proved targets, zero custom axioms; checked with `lake comparator` against [`comparator/`](comparator/) using `nanoda 0.4.32`): Theorem 4.1 is proved from the Frobenius and Galois equations of the matrices that Lemma 4.3 constructs, with the algebraic core of its proof; the deduction of Theorem A in Section 5 is proved from the conclusions of Lemma 2.7, Proposition 3.3, and Corollary 4.5, and that of Corollary A′ also uses the surjectivity of the multiplier; and steps of Lemmas 2.7, 3.1, 3.2, 4.3, 4.4, and 7.1 and of Corollary 4.5 are proved. Abelian varieties and their Galois representations are not in Lean's library, so the inputs about them enter as explicit hypotheses. Theorems B and C are not formalized. See [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact scope and verification instructions.

## License

- **Manuscript and LaTeX source (`paper/`):** Copyright © 2026 Dave Goel. All rights reserved.
- **Lean 4 formalization (`lean/`, `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).
