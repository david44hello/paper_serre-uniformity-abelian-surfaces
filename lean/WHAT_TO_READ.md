# What to read

This folder proves in Lean 4 selected algebraic and group-theoretic results of the paper *Serre's Uniformity Question for Abelian Surfaces*: Theorem 4.1 (the local obstruction to the symmetric cube) given the Frobenius and Galois equations of Lemma 4.3, the algebraic part of its proof, the deductions of Theorem A in Section 5 and of Corollary A′, the algebraic steps of Lemma 2.7, the degree counts of Lemmas 3.1 and 3.2, the principal `𝔰𝔩₂` computations of Lemma 4.4, the last step of Lemma 4.3, the numerics of Corollary 4.5, and two ring-theoretic steps in the proof of Lemma 7.1.

Abelian varieties, Galois representations on their torsion points, Breuil–Kisin modules and the field of norms are not in Lean's library and are not built here. So Theorems A, B and C, Corollary A′ and Corollary 4.5 are not formalized as statements about abelian surfaces, and Theorem 4.1 is proved from the matrices that Lemma 4.3 constructs, not from an abelian surface. Where the paper deduces a result from such inputs, the inputs enter the Lean statement as explicit, named hypotheses and the deduction is proved. No cited result is assumed by any theorem. Lean reports for every theorem only its three standard axioms `propext`, `Classical.choice` and `Quot.sound`, and there are no custom axioms; the hypotheses of each theorem are listed in its statement. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps the claims of the paper to their theorems, or says that a claim is not formalized.

## The definitions

`SerreUniformity/Defs/Basic.lean`:

- Matrices act on column vectors. `J4` is the Gram matrix of the standard alternating form on `R⁴`. `IsSimilitudeWith g μ` says `gᵀ J4 g = μ J4`; `IsSimilitude g` (`g ∈ GSp₄`) and `IsSymplectic g` (`g ∈ Sp₄`, multiplier `1`) are the groups of the paper in a symplectic basis.
- `IsScalar`, `StabilizesProperSubspace H` (a subspace `0 ≠ W ≠ K⁴` stable under `H`), `HasNonscalarCommutant H` (a non-scalar matrix commuting with `H`) and `IrreducibleScalarCommutant H` (neither).
- `sym3 g`: the symmetric cube of a `2 × 2` matrix on binary cubics in the basis `x³, x²y, xy², y³`.
- `H0`, `X0`, `Y0`: the standard triple of `𝔰𝔩₂` on binary cubics (`diag(3, 1, −1, −3)`, the raising and the lowering operator), and `principalSl2 K`, their span. `NormalizesStd B` says that conjugation by `B` maps this span into itself, and `NormalizesPrincipalSl2 G` that, in some basis over an algebraic closure, every element of `G` does.
- `LemmaTwoSevenAlternatives G`: the five alternatives (i)–(v) of Lemma 2.7 with `M = 3840`; (v) says that a subgroup of index at most `3840` acts by scalars.

`SerreUniformity/Defs/Cubic.lean`: `project M = tr(M H) H + 2 tr(M Y) X + 2 tr(M X) Y`, twenty times the trace-orthogonal projector onto the principal `𝔰𝔩₂`; `IsPrincipal ι P` says that over the field `L`, `P(M) = U · project(U⁻¹ M U) · U⁻¹` for an invertible `U`, twenty times the projector onto a conjugate of the principal `𝔰𝔩₂`; `ExactPair B C` says that `B` and `C` are nonzero, `B C = C B = 0`, and the kernel of `B` is the image of `C`.

`SerreUniformity/Defs/Transport.lean`: `SmithPair t B C` says `B = U diag(1, 1, t, t) V` and `C = V⁻¹ diag(t, t, 1, 1) U⁻¹` with `U, V` invertible, so that `C B = t I`; `DefinedAway ι u P` says that every coefficient of `P` lies in `R[1/u]`.

## Proved

Each item names the theorem and what it proves. The complete list of hypotheses of each theorem is its statement in `Paper/Statements.lean`; its row of CLAIM_MAP.tsv summarizes the scope.

Theorem 4.1, the local obstruction:

- **Theorem 4.1 given the Frobenius and Galois equations of Lemma 4.3** (`thm_4_1_laurent`). For a prime `p > max(7, 2e + 1)` with `0 < e`, a field `k` containing an algebraic closure of `𝔽_p` (in the paper, the residue field `k̄` after extension of scalars), `F = k((X))` and any Galois extension `L` of `F`: if `B = U diag(Xᵉ, Xᵉ, 1, 1) V` over `k[[X]]` with `U, V` invertible (the transpose of the matrix of Lemma 4.3), and `A` is an invertible matrix over `L` (the transpose of the solution rows of Lemma 4.3) with `A^(p) = B A` entrywise and `g(A) = A ρ(g)` for every `g ∈ Gal(L/F)`, then the image of `ρ` normalizes no principal `𝔰𝔩₂`. In the application `ρ` is the residual representation on `A[p]` restricted along `Gal(L/F) → G_{L_∞}`, so `ρ(Gal(L/F))` is a subgroup of the residual image of `G_{L_∞}`, and a principal `𝔰𝔩₂` normalized by that image would be normalized by this subgroup. The projector onto the putative principal `𝔰𝔩₂`, its invariance, its coefficients in `k((X))` and the clearing of poles are derived in the proof, not assumed.
- **The same as a matrix implication** (`thm_4_1_image`), used by the previous theorem: `R = k̄[[u]]` with residue field `k̄` (called `k` in Lean), `L` a field of characteristic `p` on which a group `Γ` acts fixing `R`, with the premise that the fixed elements of `L` lie in `R[1/u]`, and `C = uᵉ B⁻¹` in place of `B`.
- **The transport of the projector** (`thm_4_1_transport`). For a finite family of components `i` permuted by `next`, projectors `P i` (twenty times the projector onto a conjugate of the principal `𝔰𝔩₂` over `L`, with coefficients in `R[1/u]`), and Smith pairs `(B i, C i)` with `t = uᵉ`: the relations `P (next i) (B i φ(M) C i) = B i φ(P i M) C i` cannot hold for all `i` and `M`. The integrality of the projectors is proved, not assumed.
- **The obstruction after integrality** (`thm_4_1_core`), used by the previous theorems.
- **Consistency** (`thm_4_1_transport_consistent`): the hypotheses of `thm_4_1_transport` other than the transport relation can all hold (over `𝔽₁₁[X]` with `u = X`, `e = 1`, the standard projector and `B = diag(1, 1, X, X)`), so the theorem is not vacuous.
- **The steps of the printed route**: the integrality inequality (`thm_4_1_integrality`); the symmetric cube is multiplicative (`sym3_mul`) and carries Smith forms to Smith forms (`thm_4_1_sym3_smith`); the exponent list `3a₁, 2a₁ + a₂, a₁ + 2a₂, 3a₂` shifted by `v(c)` is never `0, 0, e, e` with `e ≥ 1` (`thm_4_1_exponent_list`); over a discrete valuation ring a scalar multiple of a symmetric cube never has Smith exponents `0, 0, e, e` with `e ≥ 1` (`thm_4_1_exponents`); and, over a field of characteristic different from `2` and `3`, every matrix normalizing the principal `𝔰𝔩₂` is a nonzero scalar times a symmetric cube (`thm_4_1_normalizer`).

The deductions of Theorem A and Corollary A′:

- **Section 5** (`thm_A_deduction`). For a subgroup `G` of `GL₄` over any field: if `G` satisfies the alternatives of Lemma 2.7 whenever it does not contain `Sp₄`, every subgroup of finite index at most `3840` acts irreducibly with scalar commutant (the conclusion of Proposition 3.3 for the extensions of degree at most `3840`), and `G` normalizes no principal `𝔰𝔩₂` (the conclusion of Corollary 4.5), then `Sp₄ ⊆ G`. These three inputs are not proved here: Lemma 2.7 is a finite-group result that rests on the cited classifications, and Proposition 3.3 and Corollary 4.5 are arithmetic statements about abelian surfaces. Theorem A itself is not claimed.
- **Corollary A′** (`cor_A_prime_deduction`). A group of symplectic similitudes that contains `Sp₄` and whose multipliers fill the units of the field is all of `GSp₄`.

Lemmas:

- **Lemma 2.7** (`lem_2_7_central_reduction`, `lem_2_7_case_A`, `lem_2_7_case_5`): a perfect subgroup of `Z G` with `Z` central lies in `G`; for an odd prime `ℓ`, a proper subgroup of `𝔽_ℓ^×` containing every square consists of squares; over a field of characteristic different from `2`, a group preserving a nondegenerate skew form and a nonzero symmetric form up to scalars stabilizes a proper nonzero subspace or has a subgroup of index at most `4` commuting with a non-scalar matrix.
- **Lemmas 3.1 and 3.2** (`lem_3_1_degree`, `lem_3_2_graph`, `lem_3_2_degree`): the degree counts (`ℓ ∣ n ≠ 0` and `n⁴ ≤ c ℓᵏ` with `k ≤ 3` give `ℓ ≤ c`; `ℓ⁸ d′ ≤ c ℓ⁴` with `d′ ≥ 1` gives `ℓ⁴ ≤ c`), and the linear algebra of the graph argument (`a x + b f(x) = 0` and `c x + e f(x) = 0` for all `x` force `f` scalar or `ℓ ∣ a, b, c, e`).
- **Lemma 4.3** (`lem_4_3_rank_two`): `(p − 1) v = (r − 2) e` with `e > 0`, `0 ≤ r ≤ 4` and `2e < p − 1` forces `r = 2`.
- **Lemma 4.4** (`lem_4_4_triple`, `lem_4_4_charpoly`, `lem_4_4_adjoint`, `lem_4_4_lowering`): the brackets and trace pairings `20` and `10` of the standard triple; for `M = aH + bX + cY` and `q = a² + bc`, `tr(M²) = 20q` and the characteristic polynomials `(t² − q)(t² − 9q)` and `t(t² − 4q)`; and `X Yʲ v = j(4 − j) Yʲ⁻¹ v` for `j ≥ 1`, for any triple with `[X, Y] = H`, `[H, Y] = −2Y` and any `v` with `H v = 3v`, `X v = 0`.
- **Corollary 4.5** (`cor_4_5_card`, `cor_4_5_bound`): `|GL₄(𝔽₃)| = 24261120`; and for `d ≥ 1`, `e ≤ d |GL₄(𝔽₃)|` and `p > 1 + 2d |GL₄(𝔽₃)|` give `p > max(7, 2e + 1)`.
- **Lemma 7.1** (`lem_7_1_kernel_projection`, `lem_7_1_commutant`): over a semisimple ring, `a b a = a` for some `b`, and `1 − b a` is an idempotent fixing exactly the kernel of `a` on any module; and on a faithful module, a map whose graph is killed by a matrix with columns `(x₁, x₂)` and `(a, b)`, with `(a, b)` injective, is the action of a ring element.

## Not formalized

Theorems 2.1–2.3 and Corollary 2.4 (the cited uniformity chain) and Theorem 2.6 (the cited classification of maximal subgroups) are used by no theorem here; Lemma 2.7 as a whole rests on the cited classifications. Proposition 3.3, Corollary 4.5, Remark 4.6, Theorem B with Section 6, and Theorem C with the rest of Lemma 7.1 are statements about abelian varieties. Lemma 4.3 rests on Kisin modules, semistable comparison and the field of norms. Lemma 4.2 (the cokernel of a height-one matrix over `W(k)[[u]]`, by the Auslander–Buchsbaum formula) and the integral conjugacy of Lemma 4.4 (by Hensel's lemma) are algebraic statements that the Lean route to Theorem 4.1 does not need. [AUDIT_NOTES.md](AUDIT_NOTES.md) records where a Lean proof takes a different route from the printed one.

## How this release was checked

[AUDIT.md](AUDIT.md) lists the axioms that Lean reports for every mapped theorem. `comparator/` holds the statements with their proofs left open and the configuration for `lake comparator`, which checks that the library proves exactly those statements.
