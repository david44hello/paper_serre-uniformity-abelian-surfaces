-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SerreUniformity.Defs.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Group

/-!
# Group-theoretic steps of the classification lemma and of the proof of Theorem A

This file proves the purely group-theoretic and linear-algebraic steps:

* the central reduction: a perfect subgroup contained in `Z G` with `Z` central lies in `G`;
* Case A: a proper subgroup of `𝔽_ℓ^×` containing all squares consists of squares;
* Case B (5): a group preserving an alternating form and a nonzero symmetric form, each up to
  scalars, stabilizes the radical of the symmetric form when it is degenerate, and otherwise has a
  subgroup of index at most `4` commuting with the non-scalar matrix `J⁻¹ Q`;
* the deduction of Theorem A from the classification lemma and the global and local steps;
* the deduction of Corollary A′: a group of similitudes containing `Sp₄` with all multipliers is
  all of `GSp₄`.
-/

@[expose] public section

open Matrix
open scoped commutatorElement

namespace SerreUniformity

/-! ## The central reduction -/

/-- Central factors do not change a commutator. -/
theorem h1_commutatorElement_central_mul {Γ : Type*} [Group Γ] {z w : Γ}
    (hz : z ∈ Subgroup.center Γ) (hw : w ∈ Subgroup.center Γ) (a b : Γ) :
    ⁅z * a, w * b⁆ = ⁅a, b⁆ := by
  have cz : ∀ y : Γ, z * y * z⁻¹ = y := fun y => by
    rw [← Subgroup.mem_center_iff.mp hz y, mul_inv_cancel_right]
  have cw : ∀ y : Γ, w * y * w⁻¹ = y := fun y => by
    rw [← Subgroup.mem_center_iff.mp hw y, mul_inv_cancel_right]
  calc ⁅z * a, w * b⁆ = z * (a * (w * b) * a⁻¹) * z⁻¹ * b⁻¹ * w⁻¹ := by
        rw [commutatorElement_def]; group
    _ = a * w * (b * a⁻¹ * b⁻¹) * w⁻¹ := by rw [cz]; group
    _ = w * a * (b * a⁻¹ * b⁻¹) * w⁻¹ := by rw [Subgroup.mem_center_iff.mp hw a]
    _ = w * (a * b * a⁻¹ * b⁻¹) * w⁻¹ := by group
    _ = ⁅a, b⁆ := by rw [cw, commutatorElement_def]

theorem lem_2_7_central_reduction_proof {Γ : Type*} [Group Γ] (Z G S : Subgroup Γ)
    (hZ : Z ≤ Subgroup.center Γ) (hS : ⁅S, S⁆ = S) (h : S ≤ Z ⊔ G) : S ≤ G := by
  have : Z.Normal := Subgroup.normal_of_le_center hZ
  rw [← hS, Subgroup.commutator_le]
  intro a ha b hb
  obtain ⟨z₁, hz₁, g₁, hg₁, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp (h ha)
  obtain ⟨z₂, hz₂, g₂, hg₂, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp (h hb)
  rw [h1_commutatorElement_central_mul (hZ hz₁) (hZ hz₂), commutatorElement_def]
  exact G.mul_mem (G.mul_mem (G.mul_mem hg₁ hg₂) (G.inv_mem hg₁)) (G.inv_mem hg₂)

/-! ## Case A: subgroups of `𝔽_ℓ^×` containing the squares -/

/-- A non-square unit of `𝔽_ℓ` has `x^(ℓ/2) = -1` (Euler's criterion). -/
theorem h1_units_nonsquare_pow (ℓ : ℕ) [Fact ℓ.Prime] (x : (ZMod ℓ)ˣ) (hx : ¬ IsSquare x) :
    x ^ (ℓ / 2) = -1 := by
  have h1 : ¬ x ^ (ℓ / 2) = 1 := by
    intro h
    obtain ⟨y, hy⟩ := (ZMod.euler_criterion_units ℓ x).mpr h
    exact hx ⟨y, by rw [← hy, sq]⟩
  rcases ZMod.pow_div_two_eq_neg_one_or_one ℓ (Units.ne_zero x) with h | h
  · exact absurd (Units.ext (by simpa using h)) h1
  · exact Units.ext (by simpa using h)

/-- The product of two non-squares of `𝔽_ℓ^×` is a square. -/
theorem h1_units_isSquare_mul (ℓ : ℕ) [Fact ℓ.Prime] (x y : (ZMod ℓ)ˣ) (hx : ¬ IsSquare x)
    (hy : ¬ IsSquare y) : IsSquare (x * y) := by
  obtain ⟨r, hr⟩ := (ZMod.euler_criterion_units ℓ (x * y)).mpr (by
    rw [mul_pow, h1_units_nonsquare_pow ℓ x hx, h1_units_nonsquare_pow ℓ y hy, neg_one_mul,
      neg_neg])
  exact ⟨r, by rw [← hr, sq]⟩

theorem lem_2_7_case_A_proof (ℓ : ℕ) [Fact ℓ.Prime] (_hℓ : ℓ ≠ 2) (H : Subgroup (ZMod ℓ)ˣ)
    (hsq : ∀ x : (ZMod ℓ)ˣ, x ^ 2 ∈ H) (hH : H ≠ ⊤) : ∀ y ∈ H, IsSquare y := by
  -- The argument works for every prime: `ℓ ≠ 2` is not needed.
  intro y hy
  by_contra hny
  apply hH
  rw [eq_top_iff]
  intro x _
  by_cases hx : IsSquare x
  · obtain ⟨r, rfl⟩ := hx
    simpa [sq] using hsq r
  · obtain ⟨r, hr⟩ := h1_units_isSquare_mul ℓ x y hx hny
    have hxr : x = r * r * y⁻¹ := by rw [← hr, mul_inv_cancel_right]
    rw [hxr]
    exact H.mul_mem (by simpa [sq] using hsq r) (H.inv_mem hy)

/-! ## Case B (5): an alternating and a symmetric form preserved up to scalars -/

/-- `(g⁻¹)ᵀ (gᵀ M g) g⁻¹ = M`. -/
theorem h1_conj_cancel {K : Type*} [Field K] (g : GL (Fin 4) K) (M : Matrix (Fin 4) (Fin 4) K) :
    ((g⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K)ᵀ *
        ((g : Matrix (Fin 4) (Fin 4) K)ᵀ * M * (g : Matrix (Fin 4) (Fin 4) K)) *
        ((g⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) = M := by
  have h1 : ((g⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K)ᵀ *
      (g : Matrix (Fin 4) (Fin 4) K)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.transpose_one]
  have h2 : (g : Matrix (Fin 4) (Fin 4) K) * ((g⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) =
      1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc _ = (((g⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K)ᵀ *
          (g : Matrix (Fin 4) (Fin 4) K)ᵀ) * M *
          ((g : Matrix (Fin 4) (Fin 4) K) * ((g⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K)) := by
        simp only [Matrix.mul_assoc]
    _ = M := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

/-- If `Q` is singular and `G` preserves `Q` up to scalars, `G` stabilizes the kernel of `Q`,
a proper nonzero subspace when `Q ≠ 0`. -/
theorem h1_stabilizes_ker {K : Type*} [Field K] (Q : Matrix (Fin 4) (Fin 4) K) (hQ0 : Q ≠ 0)
    (hQdet : Q.det = 0) (G : Subgroup (GL (Fin 4) K))
    (hG : ∀ g ∈ G, ∃ ν : K,
      (g : Matrix (Fin 4) (Fin 4) K)ᵀ * Q * (g : Matrix (Fin 4) (Fin 4) K) = ν • Q) :
    StabilizesProperSubspace G := by
  refine ⟨LinearMap.ker (Matrix.toLin' Q), ?_, ?_, ?_⟩
  · obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hQdet
    intro hbot
    apply hv0
    have hmem : v ∈ LinearMap.ker (Matrix.toLin' Q) := by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply]; exact hv
    rw [hbot] at hmem
    exact (Submodule.mem_bot K).mp hmem
  · intro htop
    apply hQ0
    exact (LinearEquiv.map_eq_zero_iff Matrix.toLin').mp (LinearMap.ker_eq_top.mp htop)
  · intro g hg w hw
    obtain ⟨ν, hν⟩ := hG g hg
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hw ⊢
    have e := h1_conj_cancel g Q
    rw [hν] at e
    have hw' : ((g⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) *ᵥ
        ((g : Matrix (Fin 4) (Fin 4) K) *ᵥ w) = w := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    calc Q *ᵥ ((g : Matrix (Fin 4) (Fin 4) K) *ᵥ w)
        = (((g⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K)ᵀ * (ν • Q) *
            ((g⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K)) *ᵥ
            ((g : Matrix (Fin 4) (Fin 4) K) *ᵥ w) := by rw [e]
      _ = ((g⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K)ᵀ *ᵥ (ν • (Q *ᵥ
            (((g⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) *ᵥ
              ((g : Matrix (Fin 4) (Fin 4) K) *ᵥ w)))) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
      _ = 0 := by rw [hw', hw, smul_zero, Matrix.mulVec_zero]

/-- A matrix `T` with `T g = c (g T)` and `g T ≠ 0` determines `c`. -/
theorem h1_scale_unique {K : Type*} [Field K] (T : Matrix (Fin 4) (Fin 4) K) (hT : T.det ≠ 0)
    (g : GL (Fin 4) K) (a b : K)
    (ha : T * (g : Matrix (Fin 4) (Fin 4) K) = a • ((g : Matrix (Fin 4) (Fin 4) K) * T))
    (hb : T * (g : Matrix (Fin 4) (Fin 4) K) = b • ((g : Matrix (Fin 4) (Fin 4) K) * T)) :
    a = b := by
  have hne : (g : Matrix (Fin 4) (Fin 4) K) * T ≠ 0 := by
    intro h0
    have := congrArg Matrix.det h0
    rw [Matrix.det_mul, Matrix.det_zero] at this
    exact mul_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero g) hT this
  exact smul_left_injective K hne (ha.symm.trans hb)

/-- If `T g = c (g T)` with `T` and `g` invertible `4 × 4` matrices then `c⁴ = 1`. -/
theorem h1_pow_four {K : Type*} [Field K] (T : Matrix (Fin 4) (Fin 4) K) (hT : T.det ≠ 0)
    (g : GL (Fin 4) K) (c : K)
    (h : T * (g : Matrix (Fin 4) (Fin 4) K) = c • ((g : Matrix (Fin 4) (Fin 4) K) * T)) :
    c ^ 4 = 1 := by
  have hg : (g : Matrix (Fin 4) (Fin 4) K).det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g
  have e := congrArg Matrix.det h
  rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Fintype.card_fin] at e
  apply mul_right_cancel₀ (mul_ne_zero hT hg)
  linear_combination -e

/-- The scaling factors of `T` multiply. -/
theorem h1_scale_mul {K : Type*} [Field K] (T g h : Matrix (Fin 4) (Fin 4) K) (a b : K)
    (hg : T * g = a • (g * T)) (hh : T * h = b • (h * T)) :
    T * (g * h) = (a * b) • (g * h * T) := by
  rw [← Matrix.mul_assoc, hg, Matrix.smul_mul, Matrix.mul_assoc, hh, Matrix.mul_smul, smul_smul]
  simp only [Matrix.mul_assoc]

/-- If every element of `G` rescales an invertible `T` (`T g = c_g (g T)`), then the elements
with `c_g = 1` form a subgroup of index at most `4` commuting with `T`: `g ↦ c_g` is a
homomorphism to the fourth roots of unity. -/
theorem h1_index_le_four_of_scale {K : Type*} [Field K] (T : Matrix (Fin 4) (Fin 4) K)
    (hT : T.det ≠ 0) (G : Subgroup (GL (Fin 4) K))
    (hG : ∀ g ∈ G, ∃ c : K,
      T * (g : Matrix (Fin 4) (Fin 4) K) = c • ((g : Matrix (Fin 4) (Fin 4) K) * T)) :
    ∃ H ≤ G, H.relIndex G ≠ 0 ∧ H.relIndex G ≤ 4 ∧
      ∀ h ∈ H, (h : Matrix (Fin 4) (Fin 4) K) * T = T * (h : Matrix (Fin 4) (Fin 4) K) := by
  classical
  choose c hc using hG
  have hpow : ∀ g (hg : g ∈ G), c g hg ^ 4 = 1 := fun g hg => h1_pow_four T hT g _ (hc g hg)
  have hc0 : ∀ g (hg : g ∈ G), c g hg ≠ 0 := fun g hg h0 => by
    have := hpow g hg
    rw [h0] at this
    norm_num at this
  let φ : G →* Kˣ := MonoidHom.mk' (fun x => Units.mk0 (c x.1 x.2) (hc0 x.1 x.2)) (by
    intro x y
    ext
    simp only [Units.val_mk0, Units.val_mul]
    apply h1_scale_unique T hT ((x * y : G) : GL (Fin 4) K)
    · exact hc _ _
    · simp only [Subgroup.coe_mul, Units.val_mul]
      exact h1_scale_mul T _ _ _ _ (hc x.1 x.2) (hc y.1 y.2))
  have hrange : φ.range ≤ rootsOfUnity 4 K := by
    rintro _ ⟨x, rfl⟩
    rw [mem_rootsOfUnity']
    exact hpow x.1 x.2
  have : Finite φ.range := Finite.of_injective _ (Subgroup.inclusion_injective hrange)
  have hrel : (φ.ker.map G.subtype).relIndex G = Nat.card φ.range := by
    rw [Subgroup.relIndex, ← Subgroup.comap_subtype,
      Subgroup.comap_map_eq_self_of_injective G.subtype_injective, Subgroup.index_ker]
  refine ⟨φ.ker.map G.subtype, Subgroup.map_subtype_le _, ?_, ?_, ?_⟩
  · rw [hrel]
    exact Nat.card_pos.ne'
  · rw [hrel]
    exact (Subgroup.card_le_of_le hrange).trans (card_rootsOfUnity K 4)
  · rintro h ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker] at hx
    have h1 : c x.1 x.2 = 1 := by
      have := congrArg Units.val hx
      simpa [φ] using this
    have := hc x.1 x.2
    rw [h1, one_smul] at this
    simpa using this.symm

/-- `gᵀ J g = μ J` with `J` invertible forces `μ ≠ 0`. -/
theorem h1_mult_ne_zero_of_det {K : Type*} [Field K] (J : Matrix (Fin 4) (Fin 4) K)
    (hJdet : J.det ≠ 0) (g : GL (Fin 4) K) (μ : K)
    (hμ : (g : Matrix (Fin 4) (Fin 4) K)ᵀ * J * (g : Matrix (Fin 4) (Fin 4) K) = μ • J) :
    μ ≠ 0 := by
  rintro rfl
  apply hJdet
  rw [← h1_conj_cancel g J, hμ, zero_smul, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.det_zero]

/-- With `T = J⁻¹ Q`, `gᵀ J g = μ J` and `gᵀ Q g = ν Q` give `T g = (ν / μ) g T`. -/
theorem h1_scale_of_forms {K : Type*} [Field K] (J Q : Matrix (Fin 4) (Fin 4) K)
    (hJdet : J.det ≠ 0) (g : GL (Fin 4) K) (μ ν : K)
    (hμ : (g : Matrix (Fin 4) (Fin 4) K)ᵀ * J * (g : Matrix (Fin 4) (Fin 4) K) = μ • J)
    (hν : (g : Matrix (Fin 4) (Fin 4) K)ᵀ * Q * (g : Matrix (Fin 4) (Fin 4) K) = ν • Q) :
    (J⁻¹ * Q) * (g : Matrix (Fin 4) (Fin 4) K) =
      (ν * μ⁻¹) • ((g : Matrix (Fin 4) (Fin 4) K) * (J⁻¹ * Q)) := by
  have hμ0 := h1_mult_ne_zero_of_det J hJdet g μ hμ
  have hJu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJdet
  have hA : IsUnit ((g : Matrix (Fin 4) (Fin 4) K)ᵀ * J) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero g) hJdet)
  apply hA.mul_left_cancel
  calc (g : Matrix (Fin 4) (Fin 4) K)ᵀ * J * (J⁻¹ * Q * (g : Matrix (Fin 4) (Fin 4) K))
      = (g : Matrix (Fin 4) (Fin 4) K)ᵀ * (J * J⁻¹) * Q * (g : Matrix (Fin 4) (Fin 4) K) := by
        simp only [Matrix.mul_assoc]
    _ = ν • Q := by rw [Matrix.mul_nonsing_inv J hJu, Matrix.mul_one, hν]
    _ = (ν * μ⁻¹) • ((g : Matrix (Fin 4) (Fin 4) K)ᵀ * J * (g : Matrix (Fin 4) (Fin 4) K) *
          J⁻¹ * Q) := by
        rw [hμ, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_nonsing_inv J hJu,
          Matrix.one_mul, smul_smul, mul_assoc, inv_mul_cancel₀ hμ0, mul_one]
    _ = (g : Matrix (Fin 4) (Fin 4) K)ᵀ * J *
          ((ν * μ⁻¹) • ((g : Matrix (Fin 4) (Fin 4) K) * (J⁻¹ * Q))) := by
        rw [Matrix.mul_smul]
        simp only [Matrix.mul_assoc]

/-- `J⁻¹ Q` is not scalar when `J` is skew and invertible, `Q` symmetric and nonzero, `2 ≠ 0`. -/
theorem h1_not_scalar {K : Type*} [Field K] (hK : (2 : K) ≠ 0) (J Q : Matrix (Fin 4) (Fin 4) K)
    (hJ : Jᵀ = -J) (hJdet : J.det ≠ 0) (hQ : Qᵀ = Q) (hQ0 : Q ≠ 0) : ¬ IsScalar (J⁻¹ * Q) := by
  rintro ⟨c, hc⟩
  have hQJ : Q = c • J := by
    calc Q = J * (J⁻¹ * Q) := by
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hJdet),
            Matrix.one_mul]
      _ = c • J := by rw [hc, Matrix.mul_smul, Matrix.mul_one]
  have hneg : Q = -Q := by
    calc Q = Qᵀ := hQ.symm
      _ = -Q := by rw [hQJ, Matrix.transpose_smul, hJ, smul_neg]
  apply hQ0
  have h2 : (2 : K) • Q = 0 := by
    rw [two_smul]
    nth_rewrite 2 [hneg]
    exact add_neg_cancel Q
  exact (smul_eq_zero.mp h2).resolve_left hK

theorem lem_2_7_case_5_proof {K : Type*} [Field K] (hK : (2 : K) ≠ 0)
    (J Q : Matrix (Fin 4) (Fin 4) K) (hJ : Jᵀ = -J) (hJdet : J.det ≠ 0) (hQ : Qᵀ = Q) (hQ0 : Q ≠ 0)
    (G : Subgroup (GL (Fin 4) K))
    (hG : ∀ g ∈ G, ∃ μ ν : K, (g : Matrix (Fin 4) (Fin 4) K)ᵀ * J * g = μ • J ∧
      (g : Matrix (Fin 4) (Fin 4) K)ᵀ * Q * g = ν • Q) :
    StabilizesProperSubspace G ∨
      ∃ H ≤ G, H.relIndex G ≠ 0 ∧ H.relIndex G ≤ 4 ∧ HasNonscalarCommutant H := by
  by_cases hQdet : Q.det = 0
  · left
    refine h1_stabilizes_ker Q hQ0 hQdet G (fun g hg => ?_)
    obtain ⟨μ, ν, -, hν⟩ := hG g hg
    exact ⟨ν, hν⟩
  · right
    have hT : (J⁻¹ * Q).det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact mul_ne_zero (inv_ne_zero hJdet) hQdet
    obtain ⟨H, hHG, h0, h4, hcomm⟩ := h1_index_le_four_of_scale (J⁻¹ * Q) hT G (fun g hg => by
      obtain ⟨μ, ν, hμ, hν⟩ := hG g hg
      exact ⟨ν * μ⁻¹, h1_scale_of_forms J Q hJdet g μ ν hμ hν⟩)
    exact ⟨H, hHG, h0, h4, J⁻¹ * Q, h1_not_scalar hK J Q hJ hJdet hQ hQ0, hcomm⟩

/-! ## The deduction of Theorem A -/

/-- The matrix unit `E₀₀` is not scalar. -/
theorem h1_single_not_scalar {K : Type*} [Field K] :
    ¬ IsScalar (Matrix.single (0 : Fin 4) (0 : Fin 4) (1 : K)) := by
  rintro ⟨c, hc⟩
  have h0 := congrFun (congrFun hc 0) 0
  have h1 := congrFun (congrFun hc 1) 1
  simp at h0 h1
  rw [← h0] at h1
  exact one_ne_zero h1.symm

/-- A group acting by scalars commutes with the non-scalar matrix `E₀₀`. -/
theorem h1_scalar_commutant {K : Type*} [Field K] (N : Subgroup (GL (Fin 4) K))
    (hN : ∀ n ∈ N, IsScalar (n : Matrix (Fin 4) (Fin 4) K)) : HasNonscalarCommutant N := by
  refine ⟨Matrix.single 0 0 1, h1_single_not_scalar, fun n hn => ?_⟩
  obtain ⟨c, hc⟩ := hN n hn
  rw [hc, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

theorem thm_A_deduction_proof {K : Type*} [Field K] (G : Subgroup (GL (Fin 4) K))
    (hlemma : ¬ (∀ g : GL (Fin 4) K, IsSymplectic g → g ∈ G) → LemmaTwoSevenAlternatives G)
    (hglobal : ∀ H ≤ G, H.relIndex G ≠ 0 → H.relIndex G ≤ 3840 → IrreducibleScalarCommutant H)
    (hlocal : ¬ NormalizesPrincipalSl2 G) :
    ∀ g : GL (Fin 4) K, IsSymplectic g → g ∈ G := by
  by_contra hcon
  rcases hlemma hcon with h | ⟨H, hHG, h0, h2, hH⟩ | ⟨H, hHG, h0, h4, hH⟩ | h |
      ⟨N, hNG, h0, hN, hsc⟩
  · exact (hglobal G le_rfl (by rw [Subgroup.relIndex_self]; norm_num)
      (by rw [Subgroup.relIndex_self]; norm_num)).1 h
  · exact (hglobal H hHG h0 (by omega)).1 hH
  · exact (hglobal H hHG h0 (by omega)).2 hH
  · exact hlocal h
  · exact (hglobal N hNG h0 hN).2 (h1_scalar_commutant N hsc)

/-! ## The deduction of Corollary A′ -/

/-- `J4 ≠ 0`. -/
theorem h1_J4_ne_zero {K : Type*} [Field K] : J4 K ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 2
  simp [J4] at this

/-- The multiplier of an invertible similitude is nonzero. -/
theorem h1_mult_ne_zero {K : Type*} [Field K] (g : GL (Fin 4) K) (μ : K)
    (h : IsSimilitudeWith (g : Matrix (Fin 4) (Fin 4) K) μ) : μ ≠ 0 := by
  rintro rfl
  apply h1_J4_ne_zero (K := K)
  unfold IsSimilitudeWith at h
  rw [← h1_conj_cancel g (J4 K), h, zero_smul, Matrix.mul_zero, Matrix.zero_mul]

/-- Similitudes compose, with multipliers multiplying. -/
theorem h1_similitude_mul {K : Type*} [Field K] (a b : Matrix (Fin 4) (Fin 4) K) (μ ν : K)
    (ha : IsSimilitudeWith a μ) (hb : IsSimilitudeWith b ν) : IsSimilitudeWith (a * b) (μ * ν) := by
  unfold IsSimilitudeWith at *
  calc (a * b)ᵀ * J4 K * (a * b) = bᵀ * (aᵀ * J4 K * a) * b := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (μ * ν) • J4 K := by
        rw [ha, Matrix.mul_smul, Matrix.smul_mul, hb, smul_smul, mul_comm]

/-- The inverse of a similitude with multiplier `μ` has multiplier `μ⁻¹`. -/
theorem h1_inv_similitude {K : Type*} [Field K] (h : GL (Fin 4) K) (μ : K) (hμ0 : μ ≠ 0)
    (hh : IsSimilitudeWith (h : Matrix (Fin 4) (Fin 4) K) μ) :
    IsSimilitudeWith ((h⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) μ⁻¹ := by
  unfold IsSimilitudeWith at *
  have e := h1_conj_cancel h (J4 K)
  rw [hh, Matrix.mul_smul, Matrix.smul_mul] at e
  calc _ = μ⁻¹ • (μ • (((h⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K)ᵀ * J4 K *
          ((h⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K))) := by
        rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul]
    _ = μ⁻¹ • J4 K := by rw [e]

theorem cor_A_prime_deduction_proof {K : Type*} [Field K] (G : Subgroup (GL (Fin 4) K))
    (hG : ∀ g ∈ G, IsSimilitude g) (hSp : ∀ g : GL (Fin 4) K, IsSymplectic g → g ∈ G)
    (hmult : ∀ μ : K, μ ≠ 0 → ∃ g ∈ G, IsSimilitudeWith (g : Matrix (Fin 4) (Fin 4) K) μ) :
    ∀ g : GL (Fin 4) K, g ∈ G ↔ IsSimilitude g := by
  intro g
  refine ⟨hG g, ?_⟩
  rintro ⟨μ, hμ⟩
  have hμ0 := h1_mult_ne_zero g μ hμ
  obtain ⟨h, hh, hhμ⟩ := hmult μ hμ0
  have hsymp : IsSymplectic (h⁻¹ * g) := by
    have := h1_similitude_mul _ _ _ _ (h1_inv_similitude h μ hμ0 hhμ) hμ
    rw [inv_mul_cancel₀ hμ0, ← Units.val_mul] at this
    exact this
  have hmem := G.mul_mem hh (hSp _ hsymp)
  rwa [mul_inv_cancel_left] at hmem

end SerreUniformity
