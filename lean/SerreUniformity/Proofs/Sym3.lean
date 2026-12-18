-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SerreUniformity.Defs.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# The symmetric cube of a `2 × 2` matrix

This file proves three facts about `sym3`, the symmetric cube of a `2 × 2` matrix.

* It is multiplicative: `sym3 (g * h) = sym3 g * sym3 h`.
* It carries a Smith form `U diag(x, y) V` to `Sym³ U · diag(x³, x²y, xy², y³) · Sym³ V`, and
  `Sym³ U` is invertible whenever `U` is.
* Over a discrete valuation ring with uniformizer `ϖ`, a unit times `ϖ^s` times the symmetric cube
  of `U diag(1, ϖ^a) V` (with `U`, `V` invertible) never has Smith exponents `0, 0, e, e` with
  `e > 0`. Reducing modulo the maximal ideal, the left side has rank `0`, `1` or `4` over the
  residue field, while the right side has rank `2`.
-/

@[expose] public section

open Matrix

namespace SerreUniformity

/-- The symmetric cube is multiplicative (a polynomial identity, checked entry by entry). -/
theorem h4_sym3_mul {R : Type*} [CommRing R] (g h : Matrix (Fin 2) (Fin 2) R) :
    sym3 (g * h) = sym3 g * sym3 h := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym3, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four] <;> ring

theorem sym3_mul_proof {R : Type*} [CommRing R] (g h : Matrix (Fin 2) (Fin 2) R) :
    sym3 (g * h) = sym3 g * sym3 h :=
  h4_sym3_mul g h

/-- The symmetric cube of the identity is the identity. -/
theorem h4_sym3_one {R : Type*} [CommRing R] :
    sym3 (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sym3]

/-- The symmetric cube of a diagonal matrix is diagonal. -/
theorem h4_sym3_diagonal {R : Type*} [CommRing R] (x y : R) :
    sym3 (diagonal ![x, y]) = diagonal ![x ^ 3, x ^ 2 * y, x * y ^ 2, y ^ 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sym3]

/-- The symmetric cube of an invertible matrix is invertible. -/
theorem h4_isUnit_det_sym3 {R : Type*} [CommRing R] (U : Matrix (Fin 2) (Fin 2) R)
    (hU : IsUnit U.det) : IsUnit (sym3 U).det := by
  have h1 : sym3 U * sym3 U⁻¹ = 1 := by
    rw [← h4_sym3_mul, Matrix.mul_nonsing_inv U hU, h4_sym3_one]
  have h2 : (sym3 U).det * (sym3 U⁻¹).det = 1 := by
    rw [← Matrix.det_mul, h1, Matrix.det_one]
  exact IsUnit.of_mul_eq_one _ h2

theorem thm_4_1_sym3_smith_proof {R : Type*} [CommRing R] (U V : Matrix (Fin 2) (Fin 2) R)
    (x y : R) :
    sym3 (U * diagonal ![x, y] * V) =
      sym3 U * diagonal ![x ^ 3, x ^ 2 * y, x * y ^ 2, y ^ 3] * sym3 V ∧
    (IsUnit U.det → IsUnit (sym3 U).det) :=
  ⟨by rw [h4_sym3_mul, h4_sym3_mul, h4_sym3_diagonal], h4_isUnit_det_sym3 U⟩

/-- Multiplying on both sides by invertible matrices does not change the rank. -/
theorem h4_rank_conj {K : Type*} [Field K] (A M B : Matrix (Fin 4) (Fin 4) K)
    (hA : IsUnit A.det) (hB : IsUnit B.det) : (A * M * B).rank = M.rank := by
  rw [Matrix.rank_mul_eq_left_of_isUnit_det B _ hB,
    Matrix.rank_mul_eq_right_of_isUnit_det A M hA]

/-- Multiplying by a nonzero scalar does not change the rank. -/
theorem h4_rank_smul {K : Type*} [Field K] {c : K} (hc : c ≠ 0)
    (M : Matrix (Fin 4) (Fin 4) K) : (c • M).rank = M.rank := by
  have h1 : c • M = (c • (1 : Matrix (Fin 4) (Fin 4) K)) * M := by
    rw [Matrix.smul_mul, Matrix.one_mul]
  have h2 : IsUnit (c • (1 : Matrix (Fin 4) (Fin 4) K)).det := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact (isUnit_iff_ne_zero.2 hc).pow _
  rw [h1, Matrix.rank_mul_eq_right_of_isUnit_det _ M h2]

/-- The diagonal matrix `diag(1, 1, 0, 0)` has rank `2`. -/
theorem h4_rank_diag_two {K : Type*} [Field K] :
    (diagonal ![(1 : K), 1, 0, 0]).rank = 2 := by
  classical
  rw [Matrix.rank_diagonal, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_four]
  simp

/-- The diagonal matrix `diag(1, 0, 0, 0)` has rank `1`. -/
theorem h4_rank_diag_one {K : Type*} [Field K] :
    (diagonal ![(1 : K), 0, 0, 0]).rank = 1 := by
  classical
  rw [Matrix.rank_diagonal, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_four]
  simp

/-- Reduction of a scalar multiple of a matrix. -/
theorem h4_mapMatrix_smul {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (c : R)
    (M : Matrix (Fin 4) (Fin 4) R) : f.mapMatrix (c • M) = f c • f.mapMatrix M := by
  ext i j
  simp

/-- The reduction of a matrix with unit determinant has unit determinant. -/
theorem h4_isUnit_det_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (hM : IsUnit M.det) :
    IsUnit (f.mapMatrix M).det := by
  rw [← RingHom.map_det]
  exact hM.map f

theorem thm_4_1_exponents_proof {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R]
    {ϖ : R} (hϖ : Irreducible ϖ) (U V : Matrix (Fin 2) (Fin 2) R) (hU : IsUnit U.det)
    (hV : IsUnit V.det) (w : R) (hw : IsUnit w) (a s e : ℕ)
    (U' V' : Matrix (Fin 4) (Fin 4) R) (hU' : IsUnit U'.det) (hV' : IsUnit V'.det)
    (h : (w * ϖ ^ s) • sym3 (U * diagonal ![1, ϖ ^ a] * V) =
      U' * diagonal ![1, 1, ϖ ^ e, ϖ ^ e] * V') :
    e = 0 := by
  by_contra he
  set φ := IsLocalRing.residue R
  have hϖ0 : φ ϖ = 0 := (IsLocalRing.residue_eq_zero_iff ϖ).2
    ((IsLocalRing.mem_maximalIdeal ϖ).2 hϖ.not_isUnit)
  have hϖe : φ (ϖ ^ e) = 0 := by rw [map_pow, hϖ0, zero_pow he]
  have hR : (φ.mapMatrix (U' * diagonal ![1, 1, ϖ ^ e, ϖ ^ e] * V')).rank = 2 := by
    rw [map_mul, map_mul, h4_rank_conj _ _ _ (h4_isUnit_det_map φ U' hU')
      (h4_isUnit_det_map φ V' hV')]
    have hd : φ.mapMatrix (diagonal ![1, 1, ϖ ^ e, ϖ ^ e]) = diagonal ![1, 1, 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hϖe]
    rw [hd, h4_rank_diag_two]
  rw [← h, h4_mapMatrix_smul] at hR
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    have hw0 : φ (w * ϖ ^ 0) ≠ 0 := by
      rw [pow_zero, mul_one]
      exact (hw.map φ).ne_zero
    rw [h4_rank_smul hw0, (thm_4_1_sym3_smith_proof U V 1 (ϖ ^ a)).1, map_mul, map_mul,
      h4_rank_conj _ _ _ (h4_isUnit_det_map φ _ (h4_isUnit_det_sym3 U hU))
        (h4_isUnit_det_map φ _ (h4_isUnit_det_sym3 V hV))] at hR
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      have hd : φ.mapMatrix (diagonal ![(1 : R) ^ 3, 1 ^ 2 * ϖ ^ 0, 1 * (ϖ ^ 0) ^ 2,
          (ϖ ^ 0) ^ 3]) = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      rw [hd, Matrix.rank_one, Fintype.card_fin] at hR
      omega
    · have hϖa : φ (ϖ ^ a) = 0 := by rw [map_pow, hϖ0, zero_pow ha.ne']
      have hd : φ.mapMatrix (diagonal ![(1 : R) ^ 3, 1 ^ 2 * ϖ ^ a, 1 * (ϖ ^ a) ^ 2,
          (ϖ ^ a) ^ 3]) = diagonal ![1, 0, 0, 0] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hϖa]
      rw [hd, h4_rank_diag_one] at hR
      omega
  · have hc : φ (w * ϖ ^ s) = 0 := by
      rw [map_mul, map_pow, hϖ0, zero_pow hs.ne', mul_zero]
    rw [hc, zero_smul, Matrix.rank_zero] at hR
    omega

end SerreUniformity
