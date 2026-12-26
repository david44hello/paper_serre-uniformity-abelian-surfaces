# Serre's (1972) Uniformity Question Solved for Abelian Surfaces

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v6` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/MZHJH.ADLAT  
**Preprint (Zenodo, v6):** https://doi.org/10.5281/zenodo.25670523  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25377721  
**Hexagon Math:** https://hexagonmath.org/2612.04096

## Abstract

For every d ≥ 1 we prove that there is a constant B(d) such that, for every number field K of degree at most d and every abelian surface A/K with End_{K̄}(A) = ℤ, the mod-ℓ Galois image of A contains Sp₄(𝔽_ℓ) for every prime ℓ > B(d); over ℚ it equals GSp₄(𝔽_ℓ). This settles in dimension two the analogue of Serre's 1972 uniformity question for elliptic curves. We also bound uniformly the index of the adelic Galois image inside the integral similitude group with common multiplier for any fixed number of pairwise geometrically non-isogenous such surfaces, and in any bounded dimension we obtain uniformly large projective images (⊇ PSL₂(𝔽_p)) for simple non-CM abelian varieties whose K-endomorphism algebra is a number field of degree dim A, answering a question of Ghate and Parent over ℚ. The normalizer of the principal symmetric-cube subgroup is invisible to isogeny methods; we exclude it unconditionally and explicitly, for every abelian surface over a number field of degree at most d and every ℓ > 1 + 2d |GL₄(𝔽₃)|, by showing that a Breuil–Kisin Frobenius normalizing a principal sl₂ would have elementary-divisor exponents in arithmetic progression, which the Hodge type forbids. The remaining cases follow from height-free minimal isogeny bounds obtained via Rémond's theorem, Coleman's endomorphism conjecture, and the recent proof of the weak Bombieri–Lang conjecture.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_serre-uniformity-abelian-surfaces/tree/main/lean

## Contents

- `paper/serre_uniformity_abelian_surfaces_v6.pdf`: the paper (v6, 21 pages).
- `paper/serre_uniformity_abelian_surfaces_v6.tex`: its LaTeX source.
- `paper/fig1_height_vs_prime.pdf, paper/fig2_dimension_degree_map.pdf, paper/fig3_smith_exponents.pdf`: the figures.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_serre-uniformity-abelian-surfaces/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_serre-uniformity-abelian-surfaces/blob/main/timestamps/v4/SHA256SUMS.txt) (42 files: PDF, TeX source, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 23:23:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981112** (`2026-12-21 23:57:20 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_serre-uniformity-abelian-surfaces/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_serre-uniformity-abelian-surfaces/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 01:12:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981628** (`2026-12-26 01:58:56 UTC`)
- **`v6`** — [`timestamps/v6/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_serre-uniformity-abelian-surfaces/blob/main/timestamps/v6/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v6/SHA256SUMS.txt`](https://github.com/david44hello/paper_serre-uniformity-abelian-surfaces/blob/main/timestamps/v6/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 23:40:22 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-26 23:40 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
