-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SerreUniformity.Defs.Transport
import Mathlib.Tactic.FinCases

/-! # Reduction of a complementary Smith pair -/

@[expose] public section

namespace SerreUniformity.Cubic
open Matrix

variable {R L : Type*} [CommRing R] [Field L] {B C : Mat R} {t : R}

private lemma smith_diag (t : R) :
    (diagonal ![t, t, 1, 1] : Mat R) * diagonal ![1, 1, t, t] = t • (1 : Mat R) ∧
    (diagonal ![1, 1, t, t] : Mat R) * diagonal ![t, t, 1, 1] = t • (1 : Mat R) ∧
    (diagonal ![1, 1, t, t] : Mat R) + diagonal ![t, t, 1, 1] = (1 + t) • (1 : Mat R) := by
  simp only [diagonal_mul_diagonal, diagonal_add, smul_one_eq_diagonal]
  refine ⟨congrArg diagonal ?_, congrArg diagonal ?_, congrArg diagonal ?_⟩ <;>
    funext i <;> fin_cases i <;> simp [add_comm]

private lemma combine (U V : (Mat R)ˣ) (D E : Mat R) (h : D * E = t • (1 : Mat R)) :
    ↑U * D * ↑V * (↑V⁻¹ * E * ↑U⁻¹) = t • (1 : Mat R) := by
  simp only [← mul_assoc]
  rw [mul_assoc _ (↑V : Mat R) _, Units.mul_inv, mul_one, mul_assoc _ D E, h,
    Matrix.mul_smul, mul_one, Matrix.smul_mul, Units.mul_inv]

theorem SmithPair.products (h : SmithPair t B C) :
    C * B = t • (1 : Mat R) ∧ B * C = t • (1 : Mat R) := by
  obtain ⟨U, V, rfl, rfl⟩ := h
  constructor
  · simpa only [inv_inv] using combine V⁻¹ U⁻¹ _ _ (smith_diag t).1
  · exact combine U V _ _ (smith_diag t).2.1

private lemma split_pair (h : SmithPair t B C) :
    ∃ W T : Mat R, W * B + C * T = (1 + t) • (1 : Mat R) := by
  obtain ⟨U, V, rfl, rfl⟩ := h
  refine ⟨↑V⁻¹ * ↑U⁻¹, ↑U * ↑V, ?_⟩
  simp only [← mul_assoc]
  rw [mul_assoc _ (↑U⁻¹ : Mat R) (↑U), Units.inv_mul, mul_one,
    mul_assoc _ (↑U⁻¹ : Mat R) (↑U), Units.inv_mul, mul_one, ← add_mul,
    ← mul_add, (smith_diag t).2.2, Matrix.mul_smul, mul_one, Matrix.smul_mul, Units.inv_mul]

private lemma survives (red : R →+* L) (U V : (Mat R)ˣ) (D : Mat R)
    (i : Fin 4) (hd : D i i = 1) : (↑U * D * ↑V).map red ≠ 0 := by
  intro h
  have he : (↑U⁻¹ : Mat R) * (↑U * D * ↑V) * ↑V⁻¹ = D := by
    rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc, Units.mul_inv, mul_one]
  have hh : D.map red = 0 := by
    calc
      _ = ((↑U⁻¹ : Mat R) * (↑U * D * ↑V) * ↑V⁻¹).map red := congrArg (fun Z : Mat R => Z.map red) he.symm
      _ = 0 := by rw [Matrix.map_mul, Matrix.map_mul, h, mul_zero, zero_mul]
  have hh' := congrArg (fun X : Mat L => X i i) hh
  simp [hd] at hh'

lemma base_smul (ι : R →+* L) (x : R) (M : Mat R) :
    (x • M).map ι = ι x • M.map ι := by
  ext
  simp

theorem SmithPair.exact (h : SmithPair t B C) (red : R →+* L) (ht : red t = 0) :
    ExactPair (B.map red) (C.map red) := by
  have h₁ := h.products
  obtain ⟨W, T, h₂⟩ := split_pair h
  obtain ⟨U, V, hB, hC⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hB]
    apply survives red U V _ 0
    simp
  · rw [hC]
    apply survives red V⁻¹ U⁻¹ _ 3
    simp
  · rw [← Matrix.map_mul, h₁.1, base_smul, ht, zero_smul]
  · rw [← Matrix.map_mul, h₁.2, base_smul, ht, zero_smul]
  · intro X hX
    refine ⟨T.map red * X, ?_⟩
    have hh : W.map red * B.map red + C.map red * T.map red = 1 := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add red), h₂,
        base_smul, map_add, ht, map_one, add_zero, one_smul, Matrix.map_one _ (map_zero red) (map_one red)]
    simpa [add_mul, mul_assoc, hX] using congrArg (fun Y => Y * X) hh.symm

end SerreUniformity.Cubic
