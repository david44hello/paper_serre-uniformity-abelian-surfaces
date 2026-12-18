-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SerreUniformity.Proofs.CubicSmith

/-!
# Clearing the poles of a transported projector

For a common pole bound n, multiplying through by the scaled inverse
on both sides gives a pole bound n + 2e for the Frobenius transform.
If n is positive this is strictly smaller than pn, so n can be
lowered by one. The minimum is taken over all components at once.
-/

@[expose] public section

namespace SerreUniformity.Cubic
open Matrix

variable {R L k I : Type*} [CommRing R] [Field L] [Field k]

/-- A bound on all entries of an operator, simultaneously for the whole family. -/
def Clears (ι : R →+* L) (u : R) (P : I → Mat L →ₗ[L] Mat L) (n : ℕ) : Prop :=
  ∀ i a b c d, ∃ r : R, ι u ^ n * P i (single a b 1) c d = ι r

private lemma common_pole [Finite I] {ι : R →+* L} {u : R}
    {P : I → Mat L →ₗ[L] Mat L} (h : ∀ i, DefinedAway ι u (P i)) :
    ∃ n, Clears ι u P n := by
  let J := I × Fin 4 × Fin 4 × Fin 4 × Fin 4
  have hs (j : J) := h j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2
  choose n r hr using hs
  obtain ⟨m, hm⟩ := Finite.exists_le n
  refine ⟨m, ?_⟩
  intro i a b c d
  let j : J := (i, a, b, c, d)
  obtain ⟨s, hms⟩ := Nat.exists_eq_add_of_le (hm j)
  exact ⟨u ^ s * r j, by
    rw [map_mul, map_pow, ← hr j, ← mul_assoc, ← pow_add, add_comm s, ← hms]⟩

lemma expand (P : Mat L →ₗ[L] Mat L) (M : Mat R) (ι : R →+* L) :
    P (M.map ι) = ∑ a, ∑ b, ι (M a b) • P (single a b 1) := by
  rw [matrix_eq_sum_single (M.map ι)]
  simp only [map_sum, ← map_smul, smul_single, smul_eq_mul, mul_one, Matrix.map_apply]

lemma base_sum (ι : R →+* L) (A : Fin 4 → Fin 4 → Mat R) (M : Mat R) :
    (∑ a, ∑ b, M a b • A a b).map ι =
    ∑ a, ∑ b, ι (M a b) • (A a b).map ι := by
  change ι.mapMatrix _ = _
  simp only [map_sum, RingHom.mapMatrix_apply, base_smul]

lemma lift_matrix {ι : R →+* L} {M : Mat L} (h : ∀ i j, ∃ r, M i j = ι r) :
    ∃ N : Mat R, M = N.map ι := by
  choose n hn using h
  exact ⟨of n, Matrix.ext hn⟩

lemma Clears.lift {ι : R →+* L} {u : R} {P : I → Mat L →ₗ[L] Mat L} {n : ℕ}
    (h : Clears ι u P n) (i : I) (M : Mat R) :
    ∃ N : Mat R, ι u ^ n • P i (M.map ι) = N.map ι := by
  have h' (a b : Fin 4) : ∃ A : Mat R, ι u ^ n • P i (single a b 1) = A.map ι :=
    lift_matrix (h i a b)
  choose A hA using h'
  refine ⟨∑ a, ∑ b, M a b • A a b, ?_⟩
  rw [base_sum, expand]
  simp only [Finset.smul_sum, ← hA, smul_comm (ι u ^ n)]

private lemma improve {ι : R →+* L} {red : R →+* k} {u : R} {φ : L →+* L}
    {n e p : ℕ} (hi : Function.Injective ι) (hu : u ≠ 0) (hred : ∀ x, red x = 0 ↔ u ∣ x)
    (hp : 2 * e + 1 < p) (hφ : ∀ x, φ (ι x) = ι (x ^ p))
    (x : L) (hx : ∃ r, ι u ^ (n + 1) * x = ι r)
    (hy : ∃ s, ι u ^ (n + 1 + 2 * e) * φ x = ι s) :
    ∃ t, ι u ^ n * x = ι t := by
  obtain ⟨r, hr⟩ := hx
  obtain ⟨s, hs⟩ := hy
  have hlt : n + 1 + 2 * e < p * (n + 1) := by
    have hn := Nat.le_mul_of_pos_left n (by omega : 0 < p)
    rw [Nat.mul_succ]
    omega
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt hlt
  have hpow : r ^ p = u ^ (b + 1) * s := by
    apply hi
    rw [← hφ, ← hr, map_mul, map_pow, hφ, map_pow, ← pow_mul, map_mul, map_pow, ← hs,
      ← mul_assoc, ← pow_add, hb, add_comm (b + 1), ← add_assoc]
  have hr0 : red r = 0 := by
    by_contra hne
    apply pow_ne_zero p hne
    rw [← map_pow, hpow, map_mul, map_pow, (hred u).mpr (dvd_refl u), zero_pow (by omega), zero_mul]
  obtain ⟨t, ht⟩ := (hred r).mp hr0
  refine ⟨t, mul_left_cancel₀ (show ι u ≠ 0 from fun hz => hu (hi (hz.trans (map_zero ι).symm))) ?_⟩
  rw [← mul_assoc, ← pow_succ', hr, ht, map_mul]

private lemma transformed {ι : R →+* L} {u : R} {n e : ℕ} {φ : L →+* L}
    {P : I → Mat L →ₗ[L] Mat L} (h : Clears ι u P n)
    {i j : I} {B C : Mat R} (hBC : SmithPair (u ^ e) B C)
    (htr : ∀ M : Mat L, P j (B.map ι * M.map φ * C.map ι) =
      B.map ι * (P i M).map φ * C.map ι) (a b c d : Fin 4) :
    ∃ s : R, ι u ^ (n + 2 * e) * φ (P i (single a b 1) c d) = ι s := by
  obtain ⟨N, hN⟩ := h.lift j (B * single a b 1 * C)
  have htr' := htr (single a b 1)
  simp only [map_single, map_one] at htr'
  simp only [Matrix.map_mul, map_single, map_one, htr'] at hN
  have hs : (C * N * B).map ι = ι u ^ (n + 2 * e) • (P i (single a b 1)).map φ := by
    rw [Matrix.map_mul, Matrix.map_mul, ← hN, Matrix.mul_smul, Matrix.smul_mul]
    simp only [← mul_assoc]
    rw [mul_assoc _ (C.map ι) (B.map ι), ← Matrix.map_mul,
      hBC.products.1, base_smul, Matrix.map_one _ (map_zero ι) (map_one ι), map_pow,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, smul_smul, pow_add, two_mul, pow_add, mul_assoc]
  exact ⟨(C * N * B) c d, congrArg (fun X : Mat L => X c d) hs.symm⟩

theorem integral [Finite I] (ι : R →+* L) (red : R →+* k) (hi : Function.Injective ι)
    (u : R) (hu : u ≠ 0) (hred : ∀ x, red x = 0 ↔ u ∣ x)
    (p e : ℕ) (hp : 2 * e + 1 < p)
    (φ : L →+* L) (hφ : ∀ x, φ (ι x) = ι (x ^ p))
    (next : I → I) (P : I → Mat L →ₗ[L] Mat L)
    (hden : ∀ i, DefinedAway ι u (P i))
    (B C : I → Mat R) (hBC : ∀ i, SmithPair (u ^ e) (B i) (C i))
    (htr : ∀ i (M : Mat L), P (next i) ((B i).map ι * M.map φ * (C i).map ι) =
      (B i).map ι * (P i M).map φ * (C i).map ι) :
    ∀ i (M : Mat R), ∃ N : Mat R, P i (M.map ι) = N.map ι := by
  classical
  have hex := common_pole hden
  have hz : Nat.find hex = 0 := by
    cases hh : Nat.find hex with
    | zero => rfl
    | succ n =>
      have hbound : Clears ι u P (n + 1) := hh ▸ Nat.find_spec hex
      exfalso
      apply Nat.find_min hex (show n < Nat.find hex by omega)
      intro i a b c d
      exact improve hi hu hred hp hφ _ (hbound i a b c d)
        (transformed hbound (hBC i) (htr i) a b c d)
  have hz' : Clears ι u P 0 := hz ▸ Nat.find_spec hex
  intro i M
  simpa using hz'.lift i M

end SerreUniformity.Cubic
