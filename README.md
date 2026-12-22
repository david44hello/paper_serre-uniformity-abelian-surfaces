# Serre's Uniformity Question for Abelian Surfaces

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v4` (December 21, 2026, 22:42 UTC; Lean 4 scope wording updated, mathematics and Lean source unchanged since `v2`/`v3`; first version December 18, 2026, 10:20 UTC)  
**Preprint:** [Zenodo (`v4`): 10.5281/zenodo.25453251](https://doi.org/10.5281/zenodo.25453251) · [Zenodo (`v3`): 10.5281/zenodo.25388261](https://doi.org/10.5281/zenodo.25388261) · [Zenodo (`v2`): 10.5281/zenodo.25379346](https://doi.org/10.5281/zenodo.25379346) · [Zenodo (`v1`): 10.5281/zenodo.25377722](https://doi.org/10.5281/zenodo.25377722) · [Latest version (Zenodo): 10.5281/zenodo.25377721](https://doi.org/10.5281/zenodo.25377721)  
**GitHub release tag:** [`v4`](https://github.com/david44hello/paper_serre-uniformity-abelian-surfaces/tree/v4) · **Cryptographic timestamp proofs:** [`timestamps/` on `main`](https://github.com/david44hello/paper_serre-uniformity-abelian-surfaces/tree/main/timestamps)

[Read the `v4` paper](paper/serre_uniformity_abelian_surfaces_v4.pdf) · [`v4` LaTeX source](paper/serre_uniformity_abelian_surfaces_v4.tex)

## Abstract

For every d ≥ 1 we prove that there is a constant B(d) such that, for every number field K of degree at most d and every abelian surface A/K whose geometric endomorphism ring is ℤ, the image of the mod-ℓ Galois representation of A contains Sp₄(𝔽_ℓ) for every prime ℓ > B(d); over ℚ it is all of GSp₄(𝔽_ℓ). This answers in dimension two the analogue of Serre's 1972 uniformity question for elliptic curves. We also bound the adelic index uniformly, for any fixed number of pairwise geometrically non-isogenous such surfaces, and we answer a question of Ghate and Parent on uniformly large images for abelian varieties of GL₂-type. The case of an image in the normalizer of the principal symmetric-cube subgroup is invisible to isogeny methods. We exclude it unconditionally and explicitly, for every abelian surface over a field of degree at most d and every ℓ > 1 + 2d·|GL₄(𝔽₃)|, by an integral Breuil–Kisin argument: a Frobenius normalizing a principal 𝔰𝔩₂ would have elementary divisors in arithmetic progression, which the Hodge type of an abelian surface forbids. The remaining cases follow from height-free bounds for minimal isogeny degrees, which we obtain from Rémond's work, the deduction of Coleman's endomorphism conjecture from the weak Bombieri–Lang conjecture, and the recent proof of the latter.

## Lean 4 Verification Scope

Lean 4 source: https://github.com/david44hello/paper_serre-uniformity-abelian-surfaces/tree/v4/lean (checked with `lake comparator` using `nanoda 0.4.32`). 21 of 28 checked statements (algebraic, matrix, group-theoretic, and numerical steps: steps of Lemmas 2.7, 3.2, 4.3, 4.4, and 7.1, Corollary 4.5, the algebraic core and projector-transport obstruction of Theorem 4.1, and a consistency witness) are proved unconditionally, and 7 (two formulations of Theorem 4.1 from Lemma 4.3's matrices, the Section 5 deduction of Theorem A, the deduction of Corollary A′, the degree counts of Lemmas 3.1–3.2, and the commutant step of Lemma 7.1) are proved from unformalized results of this paper (the matrix data of Lemma 4.3, the conclusions of Lemma 2.7, Proposition 3.3, Corollary 4.5, and Theorem A, and the graph-injectivity premise of Lemma 7.1), surjectivity of the cyclotomic multiplier, and the degree inequality of Corollary 2.4 (from Rémond [8]) passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Abelian varieties, Galois representations, Breuil–Kisin modules, and Theorems A, B, and C and Corollary A′ as stated are not formalized.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/serre_uniformity_abelian_surfaces_v4.pdf` | Frozen `v4` manuscript PDF (16 pages; MD5 `ed7e7e38641ebcb3cce4d384fa4e8407`) |
| `paper/serre_uniformity_abelian_surfaces_v4.tex` | Public LaTeX source for `v4` (MD5 `e1313853d721522290c67c15db52c96c`) |
| `lean/` | Lean 4 (`v4.35.0`) formalization (`21` unconditional + `7` from explicit hypotheses = `28` checked declarations, `0` custom axioms; unchanged since `v2`) |
| `comparator/` | Sandboxed `lake comparator` challenge (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`; unchanged since `v2`) |
| `SHA256SUMS` | SHA-256 checksums for the `v4` release files |

## License

- **Manuscript and LaTeX source (`paper/`):** Copyright (C) Dave Goel 2026–present. All rights reserved.
- **Lean 4 formalization (`lean/`, `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (42 files: PDF, TeX source, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 23:23:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981112** (`2026-12-21 23:57:20 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
