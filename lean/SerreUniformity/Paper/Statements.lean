-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SerreUniformity.Defs.Basic
public import SerreUniformity.Defs.Cubic
public import SerreUniformity.Defs.Transport
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.SimpleModule.Basic
public import SerreUniformity.Proofs.Sym3
public import SerreUniformity.Proofs.Counting
public import SerreUniformity.Proofs.Cubic
public import SerreUniformity.Proofs.Triple
public import SerreUniformity.Proofs.GroupSteps
public import SerreUniformity.Proofs.Semisimple
public import SerreUniformity.Proofs.Transport
public import SerreUniformity.Proofs.Normalizer
public import SerreUniformity.Proofs.Witness
public import SerreUniformity.Proofs.Image
public import SerreUniformity.Proofs.Laurent

/-!
# The formalized results

Each theorem states one result of the paper, or one step of a proof that the paper prints, named by
its number there. Abelian varieties, their Galois representations, Breuil-Kisin modules and the
arithmetic inputs of Section 2.1 are not formalized; where the paper deduces a statement from them,
the inputs enter as explicit hypotheses and the deduction is proved.
-/

@[expose] public section

open Matrix

namespace SerreUniformity

/-! ## Section 2: the classification lemma -/

/-- Lemma 2.7, the first reduction (and the same step in Case B): if `Z` is central, `S` is perfect
and `S ⊆ Z G`, then `S ⊆ G`. In the paper `S = Sp₄(𝔽_ℓ)`, and `Z` is the scalars (resp. `±1`). -/
theorem lem_2_7_central_reduction {Γ : Type*} [Group Γ] (Z G S : Subgroup Γ)
    (hZ : Z ≤ Subgroup.center Γ) (hS : ⁅S, S⁆ = S) (h : S ≤ Z ⊔ G) : S ≤ G :=
  lem_2_7_central_reduction_proof Z G S hZ hS h

/-- Lemma 2.7, Case A: a proper subgroup of `𝔽_ℓ^×` containing every square consists of squares. -/
theorem lem_2_7_case_A (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) (H : Subgroup (ZMod ℓ)ˣ)
    (hsq : ∀ x : (ZMod ℓ)ˣ, x ^ 2 ∈ H) (hH : H ≠ ⊤) : ∀ y ∈ H, IsSquare y :=
  lem_2_7_case_A_proof ℓ hℓ H hsq hH

/-- Lemma 2.7, Case B (5): a group preserving a nondegenerate skew form `J` and a nonzero symmetric
form `Q`, each up to scalars, stabilizes a proper nonzero subspace or has a subgroup of index at most
`4` commuting with a non-scalar matrix. (In the paper's proof the subspace is the radical of `Q` and
the matrix is `J⁻¹ Q`.) -/
theorem lem_2_7_case_5 {K : Type*} [Field K] (hK : (2 : K) ≠ 0)
    (J Q : Matrix (Fin 4) (Fin 4) K) (hJ : Jᵀ = -J) (hJdet : J.det ≠ 0) (hQ : Qᵀ = Q) (hQ0 : Q ≠ 0)
    (G : Subgroup (GL (Fin 4) K))
    (hG : ∀ g ∈ G, ∃ μ ν : K, (g : Matrix (Fin 4) (Fin 4) K)ᵀ * J * g = μ • J ∧
      (g : Matrix (Fin 4) (Fin 4) K)ᵀ * Q * g = ν • Q) :
    StabilizesProperSubspace G ∨
      ∃ H ≤ G, H.relIndex G ≠ 0 ∧ H.relIndex G ≤ 4 ∧ HasNonscalarCommutant H :=
  lem_2_7_case_5_proof hK J Q hJ hJdet hQ hQ0 G hG

/-! ## Section 3: the global step -/

/-- Lemma 3.1, the degree count: if `ℓ ∣ n ≠ 0` and `n⁴ ≤ c ℓ^k` with `k ≤ 3`, then `ℓ ≤ c`. -/
theorem lem_3_1_degree (ℓ k n c : ℕ) (hk : k ≤ 3) (hn : n ≠ 0) (hdvd : ℓ ∣ n)
    (hdeg : n ^ 4 ≤ c * ℓ ^ k) : ℓ ≤ c :=
  lem_3_1_degree_proof ℓ k n c hk hn hdvd hdeg

/-- Lemma 3.2, the graph argument: if `a x + b f(x) = 0` and `c x + e f(x) = 0` for all `x`, then
`f` is a scalar or `ℓ` divides `a, b, c, e`. -/
theorem lem_3_2_graph (ℓ : ℕ) [Fact ℓ.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod ℓ) V]
    [Nontrivial V] (f : V →ₗ[ZMod ℓ] V) (a b c e : ℤ)
    (h₁ : ∀ x, (a : ZMod ℓ) • x + (b : ZMod ℓ) • f x = 0)
    (h₂ : ∀ x, (c : ZMod ℓ) • x + (e : ZMod ℓ) • f x = 0) :
    (∃ t : ZMod ℓ, f = t • LinearMap.id) ∨
      ((ℓ : ℤ) ∣ a ∧ (ℓ : ℤ) ∣ b ∧ (ℓ : ℤ) ∣ c ∧ (ℓ : ℤ) ∣ e) :=
  lem_3_2_graph_proof ℓ f a b c e h₁ h₂

/-- Lemma 3.2, the degree count: `ℓ⁸ deg m' ≤ c ℓ⁴` with `deg m' ≥ 1` gives `ℓ⁴ ≤ c`. -/
theorem lem_3_2_degree (ℓ c d' : ℕ) (hd' : 1 ≤ d') (h : ℓ ^ 8 * d' ≤ c * ℓ ^ 4) : ℓ ^ 4 ≤ c :=
  lem_3_2_degree_proof ℓ c d' hd' h

/-! ## Section 4: the local obstruction to the symmetric cube -/

/-- Lemma 4.3, last step: `(p - 1) v = (r - 2) e` with `0 ≤ r ≤ 4`, `e > 0` and `2e < p - 1`
forces `r = 2`. -/
theorem lem_4_3_rank_two (p e r v : ℤ) (he : 0 < e) (hr0 : 0 ≤ r) (hr4 : r ≤ 4)
    (hp : 2 * e < p - 1) (h : (p - 1) * v = (r - 2) * e) : r = 2 :=
  lem_4_3_rank_two_proof p e r v he hr0 hr4 hp h

/-- Lemma 4.4, the standard triple: its brackets and trace pairings. -/
theorem lem_4_4_triple (R : Type*) [CommRing R] :
    X0 R * Y0 R - Y0 R * X0 R = H0 R ∧
    H0 R * X0 R - X0 R * H0 R = (2 : R) • X0 R ∧
    H0 R * Y0 R - Y0 R * H0 R = (-2 : R) • Y0 R ∧
    trace (H0 R * H0 R) = 20 ∧ trace (X0 R * Y0 R) = 10 ∧ trace (Y0 R * X0 R) = 10 ∧
    trace (H0 R * X0 R) = 0 ∧ trace (H0 R * Y0 R) = 0 ∧
    trace (X0 R * X0 R) = 0 ∧ trace (Y0 R * Y0 R) = 0 :=
  lem_4_4_triple_proof R

/-- Lemma 4.4, the characteristic polynomial on the four-dimensional representation: for
`M = aH + bX + cY` and `q = a² + bc`, `tr(M²) = 20 q` and the characteristic polynomial of `M` is
`(t² - q)(t² - 9q)`. -/
theorem lem_4_4_charpoly (R : Type*) [CommRing R] (a b c : R) :
    trace ((a • H0 R + b • X0 R + c • Y0 R) * (a • H0 R + b • X0 R + c • Y0 R)) =
      20 * (a ^ 2 + b * c) ∧
    (a • H0 R + b • X0 R + c • Y0 R).charpoly =
      (Polynomial.X ^ 2 - Polynomial.C (a ^ 2 + b * c)) *
        (Polynomial.X ^ 2 - Polynomial.C (9 * (a ^ 2 + b * c))) :=
  lem_4_4_charpoly_proof R a b c

/-- Lemma 4.4, the characteristic polynomial on the adjoint representation: the brackets of
`M = aH + bX + cY` with `H, X, Y`, and `t (t² - 4q)` for the matrix of `ad M` in the basis
`H, X, Y`. -/
theorem lem_4_4_adjoint (R : Type*) [CommRing R] (a b c : R) :
    (a • H0 R + b • X0 R + c • Y0 R) * H0 R - H0 R * (a • H0 R + b • X0 R + c • Y0 R) =
      (-2 * b) • X0 R + (2 * c) • Y0 R ∧
    (a • H0 R + b • X0 R + c • Y0 R) * X0 R - X0 R * (a • H0 R + b • X0 R + c • Y0 R) =
      (-c) • H0 R + (2 * a) • X0 R ∧
    (a • H0 R + b • X0 R + c • Y0 R) * Y0 R - Y0 R * (a • H0 R + b • X0 R + c • Y0 R) =
      b • H0 R + (-2 * a) • Y0 R ∧
    (!![0, -c, b; -2 * b, 2 * a, 0; 2 * c, 0, -2 * a] : Matrix (Fin 3) (Fin 3) R).charpoly =
      Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (4 * (a ^ 2 + b * c))) :=
  lem_4_4_adjoint_proof R a b c

/-- Lemma 4.4, the lowering relations: for any triple with `[X, Y] = H`, `[H, Y] = -2Y` and a
vector `v` with `H v = 3 v`, `X v = 0`, one has `X Y^j v = j (4 - j) Y^(j-1) v` for `j ≥ 1`. -/
theorem lem_4_4_lowering {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (H X Y : Module.End R M) (hXY : X * Y - Y * X = H) (hHY : H * Y - Y * H = (-2 : R) • Y)
    (v : M) (hv : H v = (3 : R) • v) (hXv : X v = 0) (j : ℕ) (hj : 1 ≤ j) :
    X ((Y ^ j) v) = ((j : R) * (4 - (j : R))) • (Y ^ (j - 1)) v :=
  lem_4_4_lowering_proof H X Y hXY hHY v hv hXv j hj

/-- The proof of Theorem 4.1, integrality of the projector: `p b ≥ b - 2e` and `p - 1 > 2e`
give `b ≥ 0`. -/
theorem thm_4_1_integrality (p b e : ℤ) (he : 0 ≤ e) (hp : 2 * e < p - 1)
    (h : b - 2 * e ≤ p * b) : 0 ≤ b :=
  thm_4_1_integrality_proof p b e he hp h

/-- The symmetric cube is multiplicative. -/
theorem sym3_mul {R : Type*} [CommRing R] (g h : Matrix (Fin 2) (Fin 2) R) :
    sym3 (g * h) = sym3 g * sym3 h :=
  sym3_mul_proof g h

/-- The proof of Theorem 4.1, the Smith form of a symmetric cube: if `g = U diag(x, y) V` then
`Sym³ g = Sym³ U · diag(x³, x²y, xy², y³) · Sym³ V`, and `Sym³` of an invertible matrix is
invertible (invertible integral operations stay invertible integral operations). -/
theorem thm_4_1_sym3_smith {R : Type*} [CommRing R] (U V : Matrix (Fin 2) (Fin 2) R) (x y : R) :
    sym3 (U * diagonal ![x, y] * V) =
      sym3 U * diagonal ![x ^ 3, x ^ 2 * y, x * y ^ 2, y ^ 3] * sym3 V ∧
    (IsUnit U.det → IsUnit (sym3 U).det) :=
  thm_4_1_sym3_smith_proof U V x y

/-- The proof of Theorem 4.1, the exponent count: exponents `s + 3a₁, s + 2a₁ + a₂, s + a₁ + 2a₂,
s + 3a₂` with `a₁ ≤ a₂` are never `0, 0, e, e` with `e > 0`. -/
theorem thm_4_1_exponent_list (a₁ a₂ s e : ℤ) (ha : a₁ ≤ a₂) (he : 0 < e) :
    ¬ List.Perm [s + 3 * a₁, s + 2 * a₁ + a₂, s + a₁ + 2 * a₂, s + 3 * a₂] [0, 0, e, e] :=
  thm_4_1_exponent_list_proof a₁ a₂ s e ha he

/-- The proof of Theorem 4.1, final contradiction, over a discrete valuation ring with uniformizer
`ϖ`: a unit times `ϖ^s` times the symmetric cube of `U diag(1, ϖ^a) V` (`U, V` invertible) does not
have Smith exponents `0, 0, e, e` unless `e = 0`. (A matrix `g` with exponents `a₁ ≤ a₂` is
`ϖ^a₁ U diag(1, ϖ^(a₂ - a₁)) V`, and `ϖ^(3a₁)` moves into the scalar.) -/
theorem thm_4_1_exponents {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {ϖ : R} (hϖ : Irreducible ϖ) (U V : Matrix (Fin 2) (Fin 2) R) (hU : IsUnit U.det)
    (hV : IsUnit V.det) (w : R) (hw : IsUnit w) (a s e : ℕ)
    (U' V' : Matrix (Fin 4) (Fin 4) R) (hU' : IsUnit U'.det) (hV' : IsUnit V'.det)
    (h : (w * ϖ ^ s) • sym3 (U * diagonal ![1, ϖ ^ a] * V) =
      U' * diagonal ![1, 1, ϖ ^ e, ϖ ^ e] * V') :
    e = 0 :=
  thm_4_1_exponents_proof hϖ U V hU hV w hw a s e U' V' hU' hV' h

/-- The proof of Theorem 4.1, the obstruction after integrality (a route different from the printed
one, which goes through Lemma 4.4, the normalizer and the exponents). `R` embeds in a field `L` and
maps to a field `k` in which `120` is invertible. `Q` (target) and `P` (source, the Frobenius
transform) are integral operators on `4 × 4` matrices that become, over `L`, twenty times the
trace-orthogonal projector onto a conjugate of the principal `𝔰𝔩₂`. `C = u^e B⁻¹` for the matrix `B`
of Lemma 4.3; Smith exponents `0, 0, e, e` with `e ≥ 1` make the reductions an exact pair (both
nonzero, both products zero, the image of `C` the kernel of `B`). Then the transport relation
`Q(B M C) = B P(M) C`, i.e. `P D = D φ(P)` multiplied by `u^e`, fails for some `M`. -/
theorem thm_4_1_core {R L k : Type*} [CommRing R] [Field L] [Field k]
    (ι : R →+* L) (red : R →+* k) (hi : Function.Injective ι) (hc : (120 : k) ≠ 0)
    (P Q : Cubic.Mat R → Cubic.Mat R) (hP : Cubic.IsPrincipal ι P) (hQ : Cubic.IsPrincipal ι Q)
    (B C : Cubic.Mat R) (hex : Cubic.ExactPair (B.map red) (C.map red)) :
    ¬ ∀ M, Q (B * M * C) = B * P M * C :=
  thm_4_1_core_proof ι red hi hc P Q hP hQ B C hex

/-- Theorem 4.1 as a matrix implication, given the matrix data of Lemma 4.3 and a scalar fixed-field
premise: the image of `ρ` normalizes no principal `𝔰𝔩₂`. In the application `R = k̄[[u]]` with
residue field `k̄` (called `k` here; `120` invertible, kernel `(u)`), containing an algebraic closure
of `𝔽_p` through `κ`; `L` is a separable closure of `k̄((u))` (of characteristic `p`) and
`Γ = Gal(L / k̄((u)))`, acting through `σ`, fixing `R`, whose fixed elements lie in `R[1/u]` (the
premise `hfix`); `B = U diag(1,1,u^e,u^e) V` and `C = u^e B⁻¹` with `0 < e`, `2e + 1 < p`, where `C`
is the transpose of the matrix of Lemma 4.3; `A` is the transpose of the matrix of solution rows of
Lemma 4.3, so that `φ(A) = C A` for the Frobenius `φ` of `L` and `σ_g(A) = A ρ(g)`, with `ρ` the
residual representation on `A[p]` composed with the restriction from `Γ` to the original Galois group.
Then `ρ(Γ)` is a subgroup of the residual image of `G_{L_∞}`, and a principal `𝔰𝔩₂` normalized by
that image would be normalized by `ρ(Γ)`. The hypotheses take the place of Lemmas 4.2-4.3 (Kisin
modules and the field of norms). -/
theorem thm_4_1_image {R L k Γ : Type*} [CommRing R] [Field L] [Field k] [Group Γ]
    (p e : ℕ) [Fact p.Prime] [CharP L p] (he : 0 < e) (hp : 2 * e + 1 < p)
    (ι : R →+* L) (red : R →+* k) (hi : Function.Injective ι) (hc : (120 : k) ≠ 0)
    (u : R) (hu : u ≠ 0) (hred : ∀ x, red x = 0 ↔ u ∣ x)
    (κ : AlgebraicClosure (ZMod p) →+* R)
    (σ : Γ → L →+* L) (hσ : ∀ g x, σ g (ι x) = ι x)
    (hfix : ∀ x, (∀ g, σ g x = x) → ∃ n : ℕ, ∃ r : R, ι u ^ n * x = ι r)
    (B C : Cubic.Mat R) (hBC : Cubic.SmithPair (u ^ e) B C)
    (A : GL (Fin 4) L) (ρ : Γ →* GL (Fin 4) (ZMod p))
    (hF : (A : Cubic.Mat L).map (frobenius L p) = C.map ι * (A : Cubic.Mat L))
    (hG : ∀ g, (A : Cubic.Mat L).map (σ g) = (A : Cubic.Mat L) *
      (ρ g : Cubic.Mat (ZMod p)).map ((ι.comp κ).comp (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))) :
    ¬ NormalizesPrincipalSl2 ρ.range :=
  thm_4_1_image_proof p e he hp ι red hi hc u hu hred κ σ hσ hfix B C hBC A ρ hF hG

/-- Theorem 4.1, given the Frobenius and Galois equations of Lemma 4.3 over the Laurent series field:
for a prime `p > max(7, 2e + 1)` with `0 < e`, a field `k` containing an algebraic closure of `𝔽_p`
(the residue field after extension to `k̄`), `F = k((X))` (the fraction field of `k[[X]]`) and any
Galois extension `L` of `F`: if `B = U diag(X^e, X^e, 1, 1) V` over `k[[X]]` (the transpose of the
matrix of Lemma 4.3), `A` is invertible over `L` with `A^(p) = B A` entrywise (the Frobenius
equation of the solution matrix) and `g(A) = A ρ(g)` for every `g ∈ Gal(L/F)`, then the image of `ρ`
normalizes no principal `𝔰𝔩₂`. The fixed field of `Gal(L/F)` and the clearing of poles are derived,
not assumed. -/
theorem thm_4_1_laurent (p e : ℕ) [Fact p.Prime] (he : 0 < e) (hp : max 7 (2 * e + 1) < p)
    {k F L : Type*} [Field k] [Field F] [Field L] [Algebra (PowerSeries k) F]
    [IsFractionRing (PowerSeries k) F] [Algebra F L] [IsGalois F L]
    (κ : AlgebraicClosure (ZMod p) →+* k) (B : Cubic.Mat (PowerSeries k))
    (hB : ∃ U V : (Cubic.Mat (PowerSeries k))ˣ,
      B = (U : Cubic.Mat (PowerSeries k)) * diagonal ![(PowerSeries.X : PowerSeries k) ^ e, PowerSeries.X ^ e, 1, 1] * ↑V)
    (A : GL (Fin 4) L) (ρ : (L ≃ₐ[F] L) →* GL (Fin 4) (ZMod p))
    (hF : (A : Cubic.Mat L).map (fun x => x ^ p) =
      B.map ((algebraMap F L).comp (algebraMap (PowerSeries k) F)) * (A : Cubic.Mat L))
    (hG : ∀ g : L ≃ₐ[F] L, (A : Cubic.Mat L).map g = (A : Cubic.Mat L) *
      (ρ g : Cubic.Mat (ZMod p)).map (fun x => (x.val : L))) :
    ¬ NormalizesPrincipalSl2 ρ.range :=
  thm_4_1_laurent_proof p e he hp κ B hB A ρ hF hG

/-- The proof of Theorem 4.1 from the transport of the projector on (the algebraic part, by a route
different from the printed one). `R` (in the paper `k̄[[u]]`) embeds in a field `L` (an algebraic
closure of `k̄((u))`) and maps to a field `k` with kernel `(u)`, `120` invertible in `k`; the
Frobenius `φ` of `L` restricts to `x ↦ x^p` on `R`; `0 < e` and `2e + 1 < p`. The finite family `I`
indexes the embeddings of a coefficient field, permuted by Frobenius through `next`. On component
`i`, `P i` is, over `L`, twenty times the trace-orthogonal projector onto a conjugate of the
principal `𝔰𝔩₂`, with coefficients in `R[1/u]`; `B i = U diag(1,1,u^e,u^e) V` and
`C i = u^e (B i)⁻¹ = V⁻¹ diag(u^e,u^e,1,1) U⁻¹` with `U, V` invertible over `R`. Then the Frobenius
transport relation `P(next i)(B φ(M) C) = B φ(P i M) C` (the relation `P D = D φ(P)` multiplied by
`u^e`) fails for some `i` and `M`. Integrality of the projectors is derived, not assumed. -/
theorem thm_4_1_transport {R L k I : Type*} [CommRing R] [Field L] [Field k]
    [Finite I] [Nonempty I] (ι : R →+* L) (red : R →+* k) (hi : Function.Injective ι)
    (hc : (120 : k) ≠ 0) (u : R) (hu : u ≠ 0) (hred : ∀ x, red x = 0 ↔ u ∣ x)
    (p e : ℕ) (he : 0 < e) (hp : 2 * e + 1 < p)
    (φ : L →+* L) (hφ : ∀ x, φ (ι x) = ι (x ^ p))
    (next : I → I) (P : I → Cubic.Mat L →ₗ[L] Cubic.Mat L)
    (hP : ∀ i, Cubic.IsPrincipal (RingHom.id L) (P i))
    (hden : ∀ i, Cubic.DefinedAway ι u (P i))
    (B C : I → Cubic.Mat R) (hBC : ∀ i, Cubic.SmithPair (u ^ e) (B i) (C i)) :
    ¬ ∀ i (M : Cubic.Mat L), P (next i) ((B i).map ι * M.map φ * (C i).map ι) =
      (B i).map ι * (P i M).map φ * (C i).map ι :=
  thm_4_1_transport_proof ι red hi hc u hu hred p e he hp φ hφ next P hP hden B C hBC

/-- Lean-only consistency witness for `thm_4_1_transport`: its hypotheses other than the transport
relation can all hold, over the polynomial ring `𝔽₁₁[X]` with `u = X`, `e = 1`, one component, the
standard projector and `B = diag(1, 1, X, X)`. -/
theorem thm_4_1_transport_consistent :
    ∃ (R L : Type) (_ : CommRing R) (_ : Field L) (ι : R →+* L) (red : R →+* ZMod 11) (u : R)
      (φ : L →+* L) (P : Unit → Cubic.Mat L →ₗ[L] Cubic.Mat L) (B C : Unit → Cubic.Mat R),
      Function.Injective ι ∧ (120 : ZMod 11) ≠ 0 ∧ u ≠ 0 ∧ (∀ x, red x = 0 ↔ u ∣ x) ∧
      2 * 1 + 1 < 11 ∧ (∀ x, φ (ι x) = ι (x ^ 11)) ∧
      (∀ i, Cubic.IsPrincipal (RingHom.id L) (P i)) ∧ (∀ i, Cubic.DefinedAway ι u (P i)) ∧
      (∀ i, Cubic.SmithPair (u ^ 1) (B i) (C i)) :=
  thm_4_1_transport_consistent_proof

/-- The proof of Theorem 4.1, the normalizer: over a field in which `2` and `3` are invertible, a
matrix normalizing the standard principal `𝔰𝔩₂` is a scalar times a symmetric cube. -/
theorem thm_4_1_normalizer {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (B : GL (Fin 4) K) (hB : NormalizesStd B) :
    ∃ c : K, c ≠ 0 ∧ ∃ g : GL (Fin 2) K,
      (B : Matrix (Fin 4) (Fin 4) K) = c • sym3 (g : Matrix (Fin 2) (Fin 2) K) :=
  thm_4_1_normalizer_proof h2 h3 B hB

/-- Corollary 4.5, the order: `|GL₄(𝔽₃)| = 24261120`. -/
theorem cor_4_5_card : Nat.card (GL (Fin 4) (ZMod 3)) = 24261120 :=
  cor_4_5_card_proof

/-- Corollary 4.5, the bound: `e ≤ d |GL₄(𝔽₃)|` and `p > 1 + 2d |GL₄(𝔽₃)|` give
`p > max(7, 2e + 1)`, the hypothesis of Theorem 4.1. -/
theorem cor_4_5_bound (d e p : ℕ) (hd : 1 ≤ d) (he : e ≤ d * Nat.card (GL (Fin 4) (ZMod 3)))
    (hp : 1 + 2 * d * Nat.card (GL (Fin 4) (ZMod 3)) < p) : 7 < p ∧ 2 * e + 1 < p :=
  cor_4_5_bound_proof d e p hd he hp

/-! ## Section 7: Lemma 7.1, the algebra over a semisimple ring -/

/-- Lemma 7.1, the kernel projection: in a semisimple ring every `a` has `b` with `a b a = a`, and on
any module `1 - b a` is an idempotent whose fixed vectors are exactly the kernel of `a`. -/
theorem lem_7_1_kernel_projection {R V : Type*} [Ring R] [IsSemisimpleRing R] [AddCommGroup V]
    [Module R V] (a : R) :
    ∃ b : R, a * b * a = a ∧ (1 - b * a) * (1 - b * a) = 1 - b * a ∧
      ∀ v : V, a • v = 0 ↔ (1 - b * a) • v = v :=
  lem_7_1_kernel_projection_proof a

/-- Lemma 7.1, the commutant: let a semisimple ring `R` act faithfully on `V`, and let `f : V → V`
satisfy `x₁ v + a f(v) = 0` and `x₂ v + b f(v) = 0` (the graph of `f` killed by the matrix with
columns `X = (x₁, x₂)` and `Y = (a, b)`), with `Y` injective on `V`. Then `f` is the action of an
element of `R`. -/
theorem lem_7_1_commutant {R V : Type*} [Ring R] [IsSemisimpleRing R] [AddCommGroup V]
    [Module R V] (hfaith : ∀ z : R, (∀ v : V, z • v = 0) → z = 0) (x₁ x₂ a b : R) (f : V → V)
    (hgraph : ∀ v, x₁ • v + a • f v = 0 ∧ x₂ • v + b • f v = 0)
    (hinj : ∀ v : V, a • v = 0 → b • v = 0 → v = 0) :
    ∃ r : R, ∀ v, f v = r • v :=
  lem_7_1_commutant_proof hfaith x₁ x₂ a b f hgraph hinj

/-! ## Section 5: the proof of Theorem A -/

/-- The deduction of Section 5 (stated over any field `K`; the paper's case is `K = 𝔽_ℓ`): if
`G ⊆ GL₄(K)` satisfies the alternatives of Lemma 2.7 whenever it does not contain `Sp₄(K)`, every
subgroup of finite index at most `3840` acts irreducibly with scalar commutant (Proposition 3.3,
Step 2), and `G` normalizes no principal `𝔰𝔩₂` (Corollary 4.5, Step 3), then `Sp₄(K) ⊆ G`. -/
theorem thm_A_deduction {K : Type*} [Field K] (G : Subgroup (GL (Fin 4) K))
    (hlemma : ¬ (∀ g : GL (Fin 4) K, IsSymplectic g → g ∈ G) → LemmaTwoSevenAlternatives G)
    (hglobal : ∀ H ≤ G, H.relIndex G ≠ 0 → H.relIndex G ≤ 3840 → IrreducibleScalarCommutant H)
    (hlocal : ¬ NormalizesPrincipalSl2 G) :
    ∀ g : GL (Fin 4) K, IsSymplectic g → g ∈ G :=
  thm_A_deduction_proof G hlemma hglobal hlocal

/-- The deduction of Corollary A′: a group of symplectic similitudes containing `Sp₄` whose
multipliers are all of `K^×` is all of `GSp₄(K)`. -/
theorem cor_A_prime_deduction {K : Type*} [Field K] (G : Subgroup (GL (Fin 4) K))
    (hG : ∀ g ∈ G, IsSimilitude g) (hSp : ∀ g : GL (Fin 4) K, IsSymplectic g → g ∈ G)
    (hmult : ∀ μ : K, μ ≠ 0 → ∃ g ∈ G, IsSimilitudeWith (g : Matrix (Fin 4) (Fin 4) K) μ) :
    ∀ g : GL (Fin 4) K, g ∈ G ↔ IsSimilitude g :=
  cor_A_prime_deduction_proof G hG hSp hmult

end SerreUniformity
