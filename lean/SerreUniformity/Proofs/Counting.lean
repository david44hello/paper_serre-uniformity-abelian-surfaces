-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SerreUniformity.Defs.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Counting and integer arithmetic steps

This file proves the elementary counting steps of the paper:

* the degree counts of Lemmas 3.1 and 3.2 (inequalities between natural numbers);
* the graph argument of Lemma 3.2: two linear relations `a x + b f(x) = 0`, `c x + e f(x) = 0`
  over `ℤ/ℓ` force `f` to be a scalar unless `ℓ` divides all four coefficients;
* the last step of Lemma 4.3 and the integrality step of Theorem 4.1 (integer inequalities);
* the exponent count of Theorem 4.1: the exponents of a symmetric cube are never `0, 0, e, e`
  with `e > 0`;
* the order `|GL₄(𝔽₃)| = 24261120` and the resulting bound of Corollary 4.5.
-/

@[expose] public section

open Matrix

namespace SerreUniformity

/-! ## Lemma 3.1 and Lemma 3.2: degree counts -/

/-- Lemma 3.1, the degree count. -/
theorem lem_3_1_degree_proof (ℓ k n c : ℕ) (hk : k ≤ 3) (hn : n ≠ 0) (hdvd : ℓ ∣ n)
    (hdeg : n ^ 4 ≤ c * ℓ ^ k) : ℓ ≤ c := by
  have hℓn : ℓ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero (by rintro rfl; exact hn (Nat.eq_zero_of_zero_dvd hdvd))
  have h1 : ℓ * ℓ ^ 3 ≤ c * ℓ ^ 3 := calc
    ℓ * ℓ ^ 3 = ℓ ^ 4 := by ring
    _ ≤ n ^ 4 := Nat.pow_le_pow_left hℓn 4
    _ ≤ c * ℓ ^ k := hdeg
    _ ≤ c * ℓ ^ 3 := Nat.mul_le_mul_left c (Nat.pow_le_pow_right hℓ hk)
  exact Nat.le_of_mul_le_mul_right h1 (pow_pos hℓ 3)

/-- Lemma 3.2, the degree count. -/
theorem lem_3_2_degree_proof (ℓ c d' : ℕ) (hd' : 1 ≤ d') (h : ℓ ^ 8 * d' ≤ c * ℓ ^ 4) :
    ℓ ^ 4 ≤ c := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp
  · have h1 : ℓ ^ 4 * ℓ ^ 4 ≤ c * ℓ ^ 4 := calc
      ℓ ^ 4 * ℓ ^ 4 = ℓ ^ 8 * 1 := by ring
      _ ≤ ℓ ^ 8 * d' := Nat.mul_le_mul_left _ hd'
      _ ≤ c * ℓ ^ 4 := h
    exact Nat.le_of_mul_le_mul_right h1 (pow_pos hℓ 4)

/-! ## Lemma 3.2: the graph argument -/

/-- If `a • x = 0` for every vector of a nonzero space over `ℤ/ℓ`, then `ℓ ∣ a`. -/
theorem h2_dvd_of_smul_eq_zero {ℓ : ℕ} [Fact ℓ.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod ℓ) V] [Nontrivial V] (a : ℤ) (h : ∀ x : V, (a : ZMod ℓ) • x = 0) :
    (ℓ : ℤ) ∣ a := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  by_contra hdvd
  have hne : (a : ZMod ℓ) ≠ 0 := fun h0 => hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd a ℓ).mp h0)
  apply hx
  calc x = ((a : ZMod ℓ)⁻¹ * (a : ZMod ℓ)) • x := by rw [inv_mul_cancel₀ hne, one_smul]
    _ = 0 := by rw [mul_smul, h x, smul_zero]

/-- If `a x + b f(x) = 0` for all `x` and `b ≠ 0`, then `f = -(a / b) id`. -/
theorem h2_scalar_of_ne_zero {ℓ : ℕ} [Fact ℓ.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod ℓ) V] (f : V →ₗ[ZMod ℓ] V) (a b : ZMod ℓ) (hb : b ≠ 0)
    (h : ∀ x, a • x + b • f x = 0) : ∃ t : ZMod ℓ, f = t • LinearMap.id := by
  refine ⟨-(b⁻¹ * a), LinearMap.ext fun x => ?_⟩
  have hx : b • f x = -(a • x) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h x
  simp only [LinearMap.smul_apply, LinearMap.id_apply]
  calc f x = (b⁻¹ * b) • f x := by rw [inv_mul_cancel₀ hb, one_smul]
    _ = -(b⁻¹ * a) • x := by rw [mul_smul, hx, smul_neg, ← mul_smul, neg_smul]

/-- Lemma 3.2, the graph argument. -/
theorem lem_3_2_graph_proof (ℓ : ℕ) [Fact ℓ.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod ℓ) V] [Nontrivial V] (f : V →ₗ[ZMod ℓ] V) (a b c e : ℤ)
    (h₁ : ∀ x, (a : ZMod ℓ) • x + (b : ZMod ℓ) • f x = 0)
    (h₂ : ∀ x, (c : ZMod ℓ) • x + (e : ZMod ℓ) • f x = 0) :
    (∃ t : ZMod ℓ, f = t • LinearMap.id) ∨
      ((ℓ : ℤ) ∣ a ∧ (ℓ : ℤ) ∣ b ∧ (ℓ : ℤ) ∣ c ∧ (ℓ : ℤ) ∣ e) := by
  by_cases hb : (b : ZMod ℓ) = 0
  · by_cases he : (e : ZMod ℓ) = 0
    · right
      refine ⟨h2_dvd_of_smul_eq_zero (V := V) a fun x => ?_,
        (ZMod.intCast_zmod_eq_zero_iff_dvd b ℓ).mp hb,
        h2_dvd_of_smul_eq_zero (V := V) c fun x => ?_,
        (ZMod.intCast_zmod_eq_zero_iff_dvd e ℓ).mp he⟩
      · simpa [hb] using h₁ x
      · simpa [he] using h₂ x
    · exact Or.inl (h2_scalar_of_ne_zero f _ _ he h₂)
  · exact Or.inl (h2_scalar_of_ne_zero f _ _ hb h₁)

/-! ## Lemma 4.3 and Theorem 4.1: integer steps -/

/-- Lemma 4.3, last step. -/
theorem lem_4_3_rank_two_proof (p e r v : ℤ) (he : 0 < e) (hr0 : 0 ≤ r) (hr4 : r ≤ 4)
    (hp : 2 * e < p - 1) (h : (p - 1) * v = (r - 2) * e) : r = 2 := by
  have hre : 0 ≤ r * e := mul_nonneg hr0 he.le
  have hre' : 0 ≤ (4 - r) * e := mul_nonneg (by omega) he.le
  have hv : v = 0 := by
    rcases lt_trichotomy v 0 with hv | hv | hv
    · have h1 : 0 ≤ (p - 1) * (-(v + 1)) := mul_nonneg (by omega) (by omega)
      nlinarith
    · exact hv
    · have h1 : 0 ≤ (p - 1) * (v - 1) := mul_nonneg (by omega) (by omega)
      nlinarith
  subst hv
  have h0 : (r - 2) * e = 0 := by rw [← h, mul_zero]
  rcases mul_eq_zero.mp h0 with h' | h'
  · omega
  · omega

/-- Theorem 4.1, integrality of the projector. -/
theorem thm_4_1_integrality_proof (p b e : ℤ) (he : 0 ≤ e) (hp : 2 * e < p - 1)
    (h : b - 2 * e ≤ p * b) : 0 ≤ b := by
  by_contra hb
  have h1 : 0 ≤ (p - 1) * (-(b + 1)) := mul_nonneg (by omega) (by omega)
  nlinarith

/-- Theorem 4.1, the exponent count. -/
theorem thm_4_1_exponent_list_proof (a₁ a₂ s e : ℤ) (ha : a₁ ≤ a₂) (he : 0 < e) :
    ¬ List.Perm [s + 3 * a₁, s + 2 * a₁ + a₂, s + a₁ + 2 * a₂, s + 3 * a₂] [0, 0, e, e] := by
  intro hperm
  rcases ha.lt_or_eq with hlt | heq
  · have hnd : [s + 3 * a₁, s + 2 * a₁ + a₂, s + a₁ + 2 * a₂, s + 3 * a₂].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_or, and_true, not_false_eq_true]
      omega
    have hbad := hperm.nodup_iff.mp hnd
    simp at hbad
  · subst heq
    have h0 := hperm.mem_iff.mpr (show (0 : ℤ) ∈ [0, 0, e, e] by simp)
    have h1 := hperm.mem_iff.mpr (show e ∈ [0, 0, e, e] by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1
    omega

/-! ## Corollary 4.5 -/

/-- Corollary 4.5, the order of `GL₄(𝔽₃)`. -/
theorem cor_4_5_card_proof : Nat.card (GL (Fin 4) (ZMod 3)) = 24261120 := by
  have h := Matrix.card_GL_field (𝔽 := ZMod 3) (n := 4)
  rw [ZMod.card, Fin.prod_univ_four] at h
  exact h.trans (by norm_num)

/-- Corollary 4.5, the bound. -/
theorem cor_4_5_bound_proof (d e p : ℕ) (hd : 1 ≤ d)
    (he : e ≤ d * Nat.card (GL (Fin 4) (ZMod 3)))
    (hp : 1 + 2 * d * Nat.card (GL (Fin 4) (ZMod 3)) < p) : 7 < p ∧ 2 * e + 1 < p := by
  rw [cor_4_5_card_proof] at he hp
  constructor <;> omega

end SerreUniformity
