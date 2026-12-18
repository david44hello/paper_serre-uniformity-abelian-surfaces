# Notes for readers

## Theorem 4.1: a different route after Lemma 4.3

The printed proof of Theorem 4.1 transports the projector onto the putative principal `𝔰𝔩₂`, proves it integral, identifies its image with the standard principal algebra over `k̄[[u]]` (Lemma 4.4, by Hensel's lemma), writes the conjugated Frobenius matrix as `c · Sym³(g)` (the normalizer), and compares Smith exponents. The Lean proof uses the same data and the same first steps, and replaces the basis change, the normalizer and the exponent comparison by a reduction argument. Throughout, the projectors `P` and `Q` are twenty times the trace-orthogonal projectors.

- `thm_4_1_laurent` derives the premises of `thm_4_1_image` from Galois theory: the elements of `L` fixed by `Gal(L/F)` lie in `F = k((X))`, and every element of `F` times a power of `X` lies in `k[[X]]`.
- `thm_4_1_image` starts from the matrix data of Lemma 4.3. A principal `𝔰𝔩₂` normalized by the image of `ρ` is defined over a finite field, so its conjugator is constant and has a finite Frobenius orbit; transported by `A`, the projector onto it is invariant under the group, so its coefficients lie in `k((u))`, and it satisfies the Frobenius transport relation on each component of the orbit. This is the input of `thm_4_1_transport`.
- `thm_4_1_transport`, integrality: the proof takes the least common pole bound `n` of the projector coefficients over the Frobenius orbit; a positive `n` would give `n + 2e < p n` and allow `n − 1`, so `n = 0` since `p − 1 > 2e`. This is the paper's inequality `p b ≥ b − 2e`.
- `thm_4_1_core`, reduction: with `C = uᵉ B⁻¹`, the residues `B₀` and `C₀` are nonzero, `B₀ C₀ = C₀ B₀ = 0`, and the kernel of `B₀` is the image of `C₀` (Smith exponents `0, 0, e, e`, `e ≥ 1`). Each `B₀ M C₀` squares to zero. On the target principal algebra the identity `100 tr(X²Y²) = 17 tr(X²) tr(Y²) + 24 tr(XY)²` holds over the generic fibre, hence after reduction; together with the nondegenerate pairing `tr(X Q(M)) = 20 tr(X M)`, which also survives reduction, it leaves no nonzero square-zero element in the image of `Q₀` when `120` is invertible. So `B₀ P₀(M) C₀ = 0` for every `M`. Then the image of `C₀`, a proper nonzero subspace, is stable under the reduced source algebra. For the contraction `T(M) = Σ P(E_ij) M E_ji`, the identity `(T − 11)(T − 3)(T + 9) M = 288 tr(M) I` holds generically and after reduction, and it rules out a proper nonzero invariant subspace.

In the application of `thm_4_1_laurent` (and of `thm_4_1_image`), the group is the absolute Galois group of `k̄((u))`; restricting along its map to the original Galois group `G_{L_∞}` gives a subgroup of the original residual image, and a principal `𝔰𝔩₂` normalized by the whole image would be normalized by that subgroup. `ρ` is the representation on `A[p]` itself: the solution rows of Lemma 4.3 form a basis of `A[p]`, and `A` is the transpose of the matrix of solution rows.

The steps of the printed route are also proved as separate theorems: `thm_4_1_integrality`, `sym3_mul`, `thm_4_1_sym3_smith`, `thm_4_1_exponent_list`, `thm_4_1_exponents`, `thm_4_1_normalizer`, and the computations of Lemma 4.4. The normalizer is proved without diagonalizing the image of `H`: in the two-dimensional model the images of `X` and `Y` are nilpotent with trace pairing `1`, which gives an explicit `g` whose symmetric cube intertwines them.

## Generality

Several statements are proved in more generality than the paper needs: the deduction of Section 5 and Corollary A′ over any field; Case (5) of Lemma 2.7 for any nondegenerate skew form and nonzero symmetric form over a field of characteristic different from `2`; the lowering relations of Lemma 4.4 for every `j ≥ 1`, for any triple with `[X, Y] = H` and `[H, Y] = −2Y` and any `v` with `H v = 3v` and `X v = 0`; the matrix implications `thm_4_1_image` and `thm_4_1_transport` for `p > 5` with `2e + 1 < p` (`thm_4_1_laurent` keeps the paper's `p > max(7, 2e + 1)`). Lemma 2.7 Case A is stated for odd primes `ℓ`, as in the paper.

## Smith exponents in `thm_4_1_exponents`

The statement takes `g = U diag(1, ϖᵃ) V` and the scalar `w ϖˢ` with `a, s ≥ 0`. A matrix with Smith exponents `a₁ ≤ a₂` is `ϖ^a₁ U diag(1, ϖ^(a₂ − a₁)) V`, and `ϖ^(3a₁)` moves into the scalar; the scalar exponent is nonnegative when `c · Sym³(g)` is integral. The printed exponent sentence itself is `thm_4_1_exponent_list`.
