-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SerreUniformity.Defs.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# The normalizer of the standard principal `𝔰𝔩₂`

Over a field in which `2` and `3` are invertible, every invertible `4 × 4` matrix `B` whose
conjugation action maps the span of `H0`, `X0`, `Y0` into itself is a nonzero scalar times the
symmetric cube `sym3 g` of an invertible `2 × 2` matrix `g`.

The proof works with coordinates: write `B X0 B⁻¹ = x₁ H0 + x₂ X0 + x₃ Y0` and
`B Y0 B⁻¹ = y₁ H0 + y₂ X0 + y₃ Y0`, which correspond to the trace-zero `2 × 2` matrices
`!![x₁, x₂; x₃, -x₁]` and `!![y₁, y₂; y₃, -y₁]`. The commutation relations of the triple force
both to be nilpotent and their trace pairing to be `1`. An explicit invertible `g` then
conjugates the standard pair `E₀₁, E₁₀` to this pair, and a polynomial identity shows that
`sym3 g` intertwines `X0, Y0` with the images. The quotient `(sym3 g)⁻¹ B` commutes with `X0`
and `Y0`, hence with `H0`, and is therefore scalar.
-/

@[expose] public section

open Matrix

namespace SerreUniformity

/-- The element `a H0 + b X0 + c Y0` of the standard principal `𝔰𝔩₂`, the image of the
trace-zero matrix `!![a, b; c, -a]`. -/
def h5_L (K : Type*) [Field K] (a b c : K) : Matrix (Fin 4) (Fin 4) K :=
  a • H0 K + b • X0 K + c • Y0 K

/-- The commutator of two elements of the span, in coordinates. -/
theorem h5_L_bracket {K : Type*} [Field K] (a1 a2 a3 b1 b2 b3 : K) :
    h5_L K a1 a2 a3 * h5_L K b1 b2 b3 - h5_L K b1 b2 b3 * h5_L K a1 a2 a3 =
      h5_L K (a2 * b3 - a3 * b2) (2 * (a1 * b2 - a2 * b1)) (2 * (a3 * b1 - a1 * b3)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h5_L, H0, X0, Y0] <;> ring

/-- Scalar multiples, in coordinates. -/
theorem h5_L_smul {K : Type*} [Field K] (r a b c : K) :
    r • h5_L K a b c = h5_L K (r * a) (r * b) (r * c) := by
  simp [h5_L, smul_add, smul_smul]

/-- The coordinates are determined by the matrix when `3 ≠ 0`. -/
theorem h5_L_inj {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {a1 a2 a3 b1 b2 b3 : K}
    (h : h5_L K a1 a2 a3 = h5_L K b1 b2 b3) : a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  simp only [h5_L, H0, X0, Y0, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, smul_eq_mul] at e00 e01 e10
  refine ⟨?_, ?_, ?_⟩
  · apply mul_right_cancel₀ h3
    linear_combination e00
  · linear_combination e01
  · apply mul_right_cancel₀ h3
    linear_combination e10

/-- `H0 = [X0, Y0]`. -/
theorem h5_H0_eq (K : Type*) [Field K] : H0 K = X0 K * Y0 K - Y0 K * X0 K := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H0, X0, Y0] <;> norm_num

/-- `[H0, X0] = 2 X0`. -/
theorem h5_HX (K : Type*) [Field K] : H0 K * X0 K - X0 K * H0 K = (2 : K) • X0 K := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H0, X0] <;> norm_num

/-- `[H0, Y0] = -2 Y0`. -/
theorem h5_HY (K : Type*) [Field K] : H0 K * Y0 K - Y0 K * H0 K = (-2 : K) • Y0 K := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H0, Y0] <;> norm_num

/-- `sym3 g` intertwines `X0` with the image of `g E₀₁ adj(g)`, up to the factor `det g`. -/
theorem h5_sym3_X0 {K : Type*} [Field K] (a b c d : K) :
    (a * d - b * c) • (sym3 !![a, b; c, d] * X0 K) =
      h5_L K (-(a * c)) (a ^ 2) (-(c ^ 2)) * sym3 !![a, b; c, d] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym3, h5_L, H0, X0, Y0, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- `sym3 g` intertwines `Y0` with the image of `g E₁₀ adj(g)`, up to the factor `det g`. -/
theorem h5_sym3_Y0 {K : Type*} [Field K] (a b c d : K) :
    (a * d - b * c) • (sym3 !![a, b; c, d] * Y0 K) =
      h5_L K (b * d) (-(b ^ 2)) (d ^ 2) * sym3 !![a, b; c, d] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym3, h5_L, H0, X0, Y0, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- `sym3 g * sym3 (adj g) = (det g)³`. -/
theorem h5_sym3_mul_adj {K : Type*} [Field K] (a b c d : K) :
    sym3 !![a, b; c, d] * sym3 !![d, -b; -c, a] =
      (a * d - b * c) ^ 3 • (1 : Matrix (Fin 4) (Fin 4) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym3, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- `sym3 (adj g) * sym3 g = (det g)³`. -/
theorem h5_sym3_adj_mul {K : Type*} [Field K] (a b c d : K) :
    sym3 !![d, -b; -c, a] * sym3 !![a, b; c, d] =
      (a * d - b * c) ^ 3 • (1 : Matrix (Fin 4) (Fin 4) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym3, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- `H0` is the diagonal matrix of weights `3, 1, -1, -3`. -/
theorem h5_H0_diag (K : Type*) [Field K] : H0 K = Matrix.diagonal ![3, 1, -1, -3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H0, Matrix.diagonal]

/-- A matrix commuting with `X0` and `Y0` is scalar when `2, 3 ≠ 0`. -/
theorem h5_scalar_of_comm {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (C : Matrix (Fin 4) (Fin 4) K) (hX : C * X0 K = X0 K * C) (hY : C * Y0 K = Y0 K * C) :
    C = C 0 0 • (1 : Matrix (Fin 4) (Fin 4) K) := by
  have hH : C * H0 K = H0 K * C := by
    rw [h5_H0_eq]
    calc C * (X0 K * Y0 K - Y0 K * X0 K) = (C * X0 K) * Y0 K - (C * Y0 K) * X0 K := by
          simp only [mul_sub, mul_assoc]
      _ = (X0 K * C) * Y0 K - (Y0 K * C) * X0 K := by rw [hX, hY]
      _ = X0 K * (C * Y0 K) - Y0 K * (C * X0 K) := by simp only [mul_assoc]
      _ = X0 K * (Y0 K * C) - Y0 K * (X0 K * C) := by rw [hX, hY]
      _ = (X0 K * Y0 K - Y0 K * X0 K) * C := by simp only [sub_mul, mul_assoc]
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h6 : (6 : K) ≠ 0 := by
    have : (6 : K) = 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h2 h3
  have hd : ∀ i j : Fin 4, i ≠ j →
      (![3, 1, -1, -3] : Fin 4 → K) i - (![3, 1, -1, -3] : Fin 4 → K) j ≠ 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num <;>
      first | exact h2 | exact h4 | exact h6
  have hoff : ∀ i j : Fin 4, i ≠ j → C i j = 0 := by
    intro i j hij
    have e := congrFun (congrFun hH i) j
    rw [h5_H0_diag, mul_diagonal, diagonal_mul] at e
    have hm : ((![3, 1, -1, -3] : Fin 4 → K) i - (![3, 1, -1, -3] : Fin 4 → K) j) * C i j = 0 := by
      linear_combination -e
    exact (mul_eq_zero.mp hm).resolve_left (hd i j hij)
  have e10 := congrFun (congrFun hY 1) 0
  have e21 := congrFun (congrFun hY 2) 1
  have e32 := congrFun (congrFun hY 3) 2
  simp [Y0, Matrix.mul_apply, Fin.sum_univ_four] at e10 e21 e32
  have d1 : C 1 1 = C 0 0 := mul_right_cancel₀ h3 (by linear_combination e10)
  have d2 : C 2 2 = C 1 1 := mul_right_cancel₀ h2 (by linear_combination e21)
  have d3 : C 3 3 = C 2 2 := by linear_combination e32
  ext i j
  by_cases hij : i = j
  · subst hij
    fin_cases i <;> simp [d1, d2, d3]
  · rw [hoff i j hij]
    simp [hij]

/-- Membership in the standard principal `𝔰𝔩₂`, in coordinates. -/
theorem h5_mem_principal {K : Type*} [Field K] {x : Matrix (Fin 4) (Fin 4) K}
    (hx : x ∈ principalSl2 K) : ∃ a b c : K, x = h5_L K a b c := by
  rw [principalSl2, Submodule.mem_span_triple] at hx
  obtain ⟨a, b, c, h⟩ := hx
  exact ⟨a, b, c, h.symm⟩

theorem h5_X0_mem (K : Type*) [Field K] : X0 K ∈ principalSl2 K :=
  Submodule.subset_span (by simp)

theorem h5_Y0_mem (K : Type*) [Field K] : Y0 K ∈ principalSl2 K :=
  Submodule.subset_span (by simp)

/-- Conjugation by an invertible matrix respects commutators. -/
theorem h5_conj_bracket {K : Type*} [Field K] (Bm Bi P Q : Matrix (Fin 4) (Fin 4) K)
    (hBiB : Bi * Bm = 1) :
    (Bm * P * Bi) * (Bm * Q * Bi) - (Bm * Q * Bi) * (Bm * P * Bi) =
      Bm * (P * Q - Q * P) * Bi := by
  have key : ∀ U V : Matrix (Fin 4) (Fin 4) K,
      (Bm * U * Bi) * (Bm * V * Bi) = Bm * (U * V) * Bi := by
    intro U V
    calc (Bm * U * Bi) * (Bm * V * Bi) = Bm * U * (Bi * Bm) * V * Bi := by
          simp only [mul_assoc]
      _ = Bm * (U * V) * Bi := by rw [hBiB, mul_one]; simp only [mul_assoc]
  rw [key, key, ← sub_mul, ← mul_sub]

/-- The commutation relations of the image triple: the images of `X0` and `Y0` are nilpotent
(as `2 × 2` matrices), and their trace pairing is `1` on the support of the image of `X0`. -/
theorem h5_relations {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (Bm Bi : Matrix (Fin 4) (Fin 4) K) (hBiB : Bi * Bm = 1)
    (x1 x2 x3 y1 y2 y3 : K) (hx : Bm * X0 K * Bi = h5_L K x1 x2 x3)
    (hy : Bm * Y0 K * Bi = h5_L K y1 y2 y3) :
    x1 ^ 2 + x2 * x3 = 0 ∧ y1 ^ 2 + y2 * y3 = 0 ∧
      (2 * (2 * x1 * y1 + x2 * y3 + x3 * y2 - 1)) * x1 = 0 ∧
      (2 * (2 * x1 * y1 + x2 * y3 + x3 * y2 - 1)) * x2 = 0 ∧
      (2 * (2 * x1 * y1 + x2 * y3 + x3 * y2 - 1)) * x3 = 0 := by
  have hH : Bm * H0 K * Bi =
      h5_L K (x2 * y3 - x3 * y2) (2 * (x1 * y2 - x2 * y1)) (2 * (x3 * y1 - x1 * y3)) := by
    rw [h5_H0_eq, ← h5_conj_bracket _ _ _ _ hBiB, hx, hy, h5_L_bracket]
  have E1 := h5_L_bracket (x2 * y3 - x3 * y2) (2 * (x1 * y2 - x2 * y1))
    (2 * (x3 * y1 - x1 * y3)) x1 x2 x3
  rw [← hH, ← hx, h5_conj_bracket _ _ _ _ hBiB, h5_HX, mul_smul_comm, smul_mul_assoc, hx,
    h5_L_smul] at E1
  have E2 := h5_L_bracket (x2 * y3 - x3 * y2) (2 * (x1 * y2 - x2 * y1))
    (2 * (x3 * y1 - x1 * y3)) y1 y2 y3
  rw [← hH, ← hy, h5_conj_bracket _ _ _ _ hBiB, h5_HY, mul_smul_comm, smul_mul_assoc, hy,
    h5_L_smul] at E2
  obtain ⟨a1, b1, c1⟩ := h5_L_inj h3 E1
  obtain ⟨a2, b2, c2⟩ := h5_L_inj h3 E2
  have h22 : (2 : K) * 2 ≠ 0 := mul_ne_zero h2 h2
  have hqx : x1 ^ 2 + x2 * x3 = 0 := by
    have : (2 : K) * 2 * (x1 ^ 2 + x2 * x3) = 0 := by
      linear_combination 2 * x1 * a1 + x2 * c1 + x3 * b1
    exact (mul_eq_zero.mp this).resolve_left h22
  have hqy : y1 ^ 2 + y2 * y3 = 0 := by
    have : (2 : K) * 2 * (y1 ^ 2 + y2 * y3) = 0 := by
      linear_combination -(2 * y1 * a2 + y2 * c2 + y3 * b2)
    exact (mul_eq_zero.mp this).resolve_left h22
  refine ⟨hqx, hqy, ?_, ?_, ?_⟩
  · linear_combination -a1 + 4 * y1 * hqx
  · linear_combination -b1 + 4 * y2 * hqx
  · linear_combination -c1 + 4 * y3 * hqx

/-- An explicit `2 × 2` matrix `!![a, b; c, d]` conjugating `E₀₁, E₁₀` to the nilpotent pair
`!![x₁, x₂; x₃, -x₁]`, `!![y₁, y₂; y₃, -y₁]` with trace pairing `1`, stated through
`g E₀₁ adj(g) = det(g) · (image of E₀₁)` and the same for `E₁₀`. -/
theorem h5_exists_g {K : Type*} [Field K] (x1 x2 x3 y1 y2 y3 : K)
    (hx : ¬ (x1 = 0 ∧ x2 = 0 ∧ x3 = 0)) (hqx : x1 ^ 2 + x2 * x3 = 0)
    (hqy : y1 ^ 2 + y2 * y3 = 0) (ht : 2 * x1 * y1 + x2 * y3 + x3 * y2 = 1) :
    ∃ a b c d : K, a * d - b * c ≠ 0 ∧
      -(a * c) = (a * d - b * c) * x1 ∧ a ^ 2 = (a * d - b * c) * x2 ∧
      -(c ^ 2) = (a * d - b * c) * x3 ∧ b * d = (a * d - b * c) * y1 ∧
      -(b ^ 2) = (a * d - b * c) * y2 ∧ d ^ 2 = (a * d - b * c) * y3 := by
  by_cases hx3 : x3 = 0
  · subst hx3
    have hx1 : x1 = 0 := by
      have : x1 ^ 2 = 0 := by linear_combination hqx
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    subst hx1
    have hx2 : x2 ≠ 0 := fun h => hx ⟨rfl, h, rfl⟩
    have ht' : x2 * y3 = 1 := by linear_combination ht
    have hD : x2 * (y3 * x2) - y1 * x2 * 0 = x2 := by linear_combination x2 * ht'
    refine ⟨x2, y1 * x2, 0, y3 * x2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hD]
    · exact hx2
    · ring
    · ring
    · ring
    · linear_combination y1 * x2 * ht'
    · linear_combination -x2 ^ 2 * hqy + x2 * y2 * ht'
    · linear_combination x2 * y3 * ht'
  · have hD : x1 * (y3 * x1 - y1 * x3) - (y1 * x1 + y2 * x3) * x3 = -x3 := by
      linear_combination y3 * hqx - x3 * ht
    refine ⟨x1, y1 * x1 + y2 * x3, x3, y3 * x1 - y1 * x3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [hD]
    · exact neg_ne_zero.mpr hx3
    · ring
    · linear_combination hqx
    · ring
    · linear_combination y1 * y3 * hqx + x1 * x3 * hqy - x3 * y1 * ht
    · linear_combination -x1 ^ 2 * hqy + y2 * y3 * hqx - x3 * y2 * ht
    · linear_combination y3 ^ 2 * hqx + x3 ^ 2 * hqy - x3 * y3 * ht

/-- The core statement, for a matrix `Bm` with two-sided inverse `Bi`. -/
theorem h5_main {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (Bm Bi : Matrix (Fin 4) (Fin 4) K) (hBBi : Bm * Bi = 1) (hBiB : Bi * Bm = 1)
    (hN : ∀ x ∈ principalSl2 K, Bm * x * Bi ∈ principalSl2 K) :
    ∃ c : K, c ≠ 0 ∧ ∃ G : Matrix (Fin 2) (Fin 2) K, G.det ≠ 0 ∧ Bm = c • sym3 G := by
  obtain ⟨x1, x2, x3, hx⟩ := h5_mem_principal (hN _ (h5_X0_mem K))
  obtain ⟨y1, y2, y3, hy⟩ := h5_mem_principal (hN _ (h5_Y0_mem K))
  obtain ⟨hqx, hqy, r1, r2, r3⟩ := h5_relations h2 h3 Bm Bi hBiB x1 x2 x3 y1 y2 y3 hx hy
  have hxne : ¬ (x1 = 0 ∧ x2 = 0 ∧ x3 = 0) := by
    rintro ⟨rfl, rfl, rfl⟩
    have h0 : Bm * X0 K * Bi = 0 := by rw [hx]; simp [h5_L]
    have : X0 K = 0 := by
      calc X0 K = Bi * (Bm * X0 K * Bi) * Bm := by
            simp only [← mul_assoc, hBiB, one_mul]; rw [mul_assoc, hBiB, mul_one]
        _ = 0 := by rw [h0]; simp
    have e := congrFun (congrFun this 0) 1
    simp [X0] at e
  have ht : 2 * x1 * y1 + x2 * y3 + x3 * y2 = 1 := by
    by_contra hne
    have hne' : 2 * (2 * x1 * y1 + x2 * y3 + x3 * y2 - 1) ≠ 0 :=
      mul_ne_zero h2 (sub_ne_zero.mpr hne)
    exact hxne ⟨(mul_eq_zero.mp r1).resolve_left hne', (mul_eq_zero.mp r2).resolve_left hne',
      (mul_eq_zero.mp r3).resolve_left hne'⟩
  obtain ⟨a, b, c, d, hD, g1, g2, g3, g4, g5, g6⟩ := h5_exists_g x1 x2 x3 y1 y2 y3 hxne hqx hqy ht
  set D := a * d - b * c with hDdef
  set S := sym3 !![a, b; c, d] with hS
  set Si := (D ^ 3)⁻¹ • sym3 !![d, -b; -c, a] with hSi
  have hD3 : D ^ 3 ≠ 0 := pow_ne_zero 3 hD
  have hSSi : S * Si = 1 := by
    rw [hS, hSi, mul_smul_comm, h5_sym3_mul_adj, smul_smul, inv_mul_cancel₀ hD3, one_smul]
  have hSiS : Si * S = 1 := by
    rw [hS, hSi, smul_mul_assoc, h5_sym3_adj_mul, smul_smul, inv_mul_cancel₀ hD3, one_smul]
  have hSX : S * X0 K = h5_L K x1 x2 x3 * S := by
    have e := h5_sym3_X0 (K := K) a b c d
    rw [g1, g2, g3, ← h5_L_smul, smul_mul_assoc] at e
    exact smul_right_injective _ hD e
  have hSY : S * Y0 K = h5_L K y1 y2 y3 * S := by
    have e := h5_sym3_Y0 (K := K) a b c d
    rw [g4, g5, g6, ← h5_L_smul, smul_mul_assoc] at e
    exact smul_right_injective _ hD e
  -- `B` intertwines `X0, Y0` with their images
  have hBX : Bm * X0 K = h5_L K x1 x2 x3 * Bm := by
    rw [← hx, mul_assoc _ Bi, hBiB, mul_one]
  have hBY : Bm * Y0 K = h5_L K y1 y2 y3 * Bm := by
    rw [← hy, mul_assoc _ Bi, hBiB, mul_one]
  -- the inverse of `sym3 g` intertwines the other way
  have hXSi : X0 K * Si = Si * h5_L K x1 x2 x3 := by
    calc X0 K * Si = Si * (S * X0 K) * Si := by
          rw [← mul_assoc, hSiS, one_mul]
      _ = Si * h5_L K x1 x2 x3 := by
          rw [hSX, mul_assoc, mul_assoc, hSSi, mul_one]
  have hYSi : Y0 K * Si = Si * h5_L K y1 y2 y3 := by
    calc Y0 K * Si = Si * (S * Y0 K) * Si := by
          rw [← mul_assoc, hSiS, one_mul]
      _ = Si * h5_L K y1 y2 y3 := by
          rw [hSY, mul_assoc, mul_assoc, hSSi, mul_one]
  have hCX : (Si * Bm) * X0 K = X0 K * (Si * Bm) := by
    rw [mul_assoc, hBX, ← mul_assoc, ← mul_assoc, hXSi]
  have hCY : (Si * Bm) * Y0 K = Y0 K * (Si * Bm) := by
    rw [mul_assoc, hBY, ← mul_assoc, ← mul_assoc, hYSi]
  obtain ⟨s, hs⟩ : ∃ s : K, Si * Bm = s • (1 : Matrix (Fin 4) (Fin 4) K) :=
    ⟨_, h5_scalar_of_comm h2 h3 _ hCX hCY⟩
  have hBeq : Bm = s • S := by
    calc Bm = S * (Si * Bm) := by rw [← mul_assoc, hSSi, one_mul]
      _ = s • S := by rw [hs, mul_smul_comm, mul_one]
  refine ⟨s, ?_, !![a, b; c, d], ?_, hBeq⟩
  · rintro rfl
    rw [zero_smul] at hBeq
    rw [hBeq, zero_mul] at hBBi
    exact zero_ne_one hBBi
  · rw [Matrix.det_fin_two_of]
    exact hD

/-- **The normalizer.** Over a field in which `2` and `3` are invertible, a matrix
normalizing the standard principal `𝔰𝔩₂` is a nonzero scalar times a symmetric cube. -/
theorem thm_4_1_normalizer_proof {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (B : GL (Fin 4) K) (hB : NormalizesStd B) :
    ∃ c : K, c ≠ 0 ∧ ∃ g : GL (Fin 2) K,
      (B : Matrix (Fin 4) (Fin 4) K) = c • sym3 (g : Matrix (Fin 2) (Fin 2) K) := by
  obtain ⟨c, hc, G, hG, hBG⟩ := h5_main h2 h3 (B : Matrix (Fin 4) (Fin 4) K)
    ((B⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) B.mul_inv B.inv_mul hB
  exact ⟨c, hc, Matrix.GeneralLinearGroup.mkOfDetNeZero G hG, hBG⟩

end SerreUniformity
