-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SerreUniformity.Defs.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The principal `𝔰𝔩₂` triple on binary cubics

This file proves the computations about the standard principal `𝔰𝔩₂` triple `H0, X0, Y0`:
the bracket relations and the trace form values, the characteristic polynomial of `M = aH + bX + cY`
on the four-dimensional representation and on the adjoint representation, and the lowering
relations `X Y^j v = j (4 - j) Y^(j-1) v` for a highest-weight vector `v` of weight `3`.
-/

@[expose] public section

open Matrix

namespace SerreUniformity

/-- The matrix `aH + bX + cY` written out entry by entry. -/
theorem h3_M_eq (R : Type*) [CommRing R] (a b c : R) :
    a • H0 R + b • X0 R + c • Y0 R =
      !![3 * a, b, 0, 0; 3 * c, a, 2 * b, 0; 0, 2 * c, -a, 3 * b; 0, 0, c, -3 * a] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H0, X0, Y0] <;> ring

/-- The determinant of a `4 × 4` matrix, expanded along the first row. -/
theorem h3_det_fin_four {S : Type*} [CommRing S] (A : Matrix (Fin 4) (Fin 4) S) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 +
          A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 +
          A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 +
          A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 +
          A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, Fin.succAbove]
  ring

theorem lem_4_4_triple_proof (R : Type*) [CommRing R] :
    X0 R * Y0 R - Y0 R * X0 R = H0 R ∧
    H0 R * X0 R - X0 R * H0 R = (2 : R) • X0 R ∧
    H0 R * Y0 R - Y0 R * H0 R = (-2 : R) • Y0 R ∧
    trace (H0 R * H0 R) = 20 ∧ trace (X0 R * Y0 R) = 10 ∧ trace (Y0 R * X0 R) = 10 ∧
    trace (H0 R * X0 R) = 0 ∧ trace (H0 R * Y0 R) = 0 ∧
    trace (X0 R * X0 R) = 0 ∧ trace (Y0 R * Y0 R) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [H0, X0, Y0] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [H0, X0] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [H0, Y0] <;> ring
  all_goals simp [H0, X0, Y0, Matrix.trace, Fin.sum_univ_four]
  all_goals norm_num

theorem lem_4_4_charpoly_proof (R : Type*) [CommRing R] (a b c : R) :
    trace ((a • H0 R + b • X0 R + c • Y0 R) * (a • H0 R + b • X0 R + c • Y0 R)) =
      20 * (a ^ 2 + b * c) ∧
    (a • H0 R + b • X0 R + c • Y0 R).charpoly =
      (Polynomial.X ^ 2 - Polynomial.C (a ^ 2 + b * c)) *
        (Polynomial.X ^ 2 - Polynomial.C (9 * (a ^ 2 + b * c))) := by
  rw [h3_M_eq]
  constructor
  · simp [Matrix.trace, Fin.sum_univ_four]
    ring
  · rw [Matrix.charpoly, h3_det_fin_four]
    simp [Polynomial.C_mul, Polynomial.C_add, Polynomial.C_neg, Polynomial.C_ofNat]
    ring

theorem lem_4_4_adjoint_proof (R : Type*) [CommRing R] (a b c : R) :
    (a • H0 R + b • X0 R + c • Y0 R) * H0 R - H0 R * (a • H0 R + b • X0 R + c • Y0 R) =
      (-2 * b) • X0 R + (2 * c) • Y0 R ∧
    (a • H0 R + b • X0 R + c • Y0 R) * X0 R - X0 R * (a • H0 R + b • X0 R + c • Y0 R) =
      (-c) • H0 R + (2 * a) • X0 R ∧
    (a • H0 R + b • X0 R + c • Y0 R) * Y0 R - Y0 R * (a • H0 R + b • X0 R + c • Y0 R) =
      b • H0 R + (-2 * a) • Y0 R ∧
    (!![0, -c, b; -2 * b, 2 * a, 0; 2 * c, 0, -2 * a] : Matrix (Fin 3) (Fin 3) R).charpoly =
      Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (4 * (a ^ 2 + b * c))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h3_M_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H0, X0, Y0] <;> ring
  · rw [h3_M_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H0, X0] <;> ring
  · rw [h3_M_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H0, Y0] <;> ring
  · rw [Matrix.charpoly, det_fin_three]
    simp [Polynomial.C_mul, Polynomial.C_add, Polynomial.C_neg, Polynomial.C_ofNat]
    ring

section Lowering

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The weight of `Y^k v`: `H (Y^k v) = (3 - 2k) Y^k v`. -/
theorem h3_weight (H Y : Module.End R M) (hHY : H * Y - Y * H = (-2 : R) • Y)
    (v : M) (hv : H v = (3 : R) • v) (k : ℕ) :
    H ((Y ^ k) v) = ((3 : R) - 2 * k) • (Y ^ k) v := by
  have hpt : ∀ w : M, H (Y w) = Y (H w) + (-2 : R) • Y w := fun w => by
    have := congrArg (fun T : Module.End R M => T w) hHY
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at this
    rw [← this]
    abel
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, hpt, ih, map_smul, ← Module.End.mul_apply, ← pow_succ',
      ← add_smul]
    congr 1
    push_cast
    ring

/-- The lowering relation in shifted form: `X (Y^(j+1) v) = (j + 1)(3 - j) Y^j v`. -/
theorem h3_lower_succ (H X Y : Module.End R M) (hXY : X * Y - Y * X = H)
    (hHY : H * Y - Y * H = (-2 : R) • Y)
    (v : M) (hv : H v = (3 : R) • v) (hXv : X v = 0) (j : ℕ) :
    X ((Y ^ (j + 1)) v) = (((j : R) + 1) * (3 - j)) • (Y ^ j) v := by
  have hpt : ∀ w : M, X (Y w) = Y (X w) + H w := fun w => by
    have := congrArg (fun T : Module.End R M => T w) hXY
    simp only [LinearMap.sub_apply, Module.End.mul_apply] at this
    rw [← this]
    abel
  induction j with
  | zero => simp [hpt, hXv, hv]
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, hpt, ih, map_smul, ← Module.End.mul_apply, ← pow_succ',
      h3_weight H Y hHY v hv, ← add_smul]
    congr 1
    push_cast
    ring

theorem lem_4_4_lowering_proof {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (H X Y : Module.End R M) (hXY : X * Y - Y * X = H) (hHY : H * Y - Y * H = (-2 : R) • Y)
    (v : M) (hv : H v = (3 : R) • v) (hXv : X v = 0) (j : ℕ) (hj : 1 ≤ j) :
    X ((Y ^ j) v) = ((j : R) * (4 - (j : R))) • (Y ^ (j - 1)) v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [Nat.add_sub_cancel, h3_lower_succ H X Y hXY hHY v hv hXv k]
  congr 1
  push_cast
  ring

end Lowering

end SerreUniformity
