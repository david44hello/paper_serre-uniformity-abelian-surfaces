-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SerreUniformity.Proofs.CubicIdentities
import Mathlib.Tactic.NormNum

/-!
# Obstruction to transport of the principal projector

In the residue field the image of the transport map consists of
square-zero matrices. The quartic trace identity implies that its
intersection with the target principal algebra is zero. Thus the
source principal algebra preserves the kernel of B after reduction.
The Casimir identity rules out this invariant kernel.
-/

@[expose] public section

namespace SerreUniformity
namespace Cubic
open Matrix

variable {R L k : Type*} [CommRing R] [Field L] [Field k]

private lemma trace_map (f : R →+* L) (M : Mat R) :
    f (trace M) = trace (M.map f) := by
  simp [trace]

private lemma trace_conj {U V : Mat L} (h : V * U = 1) (M : Mat L) :
    trace (U * M * V) = trace M := by
  rw [trace_mul_cycle, h, one_mul]

private lemma mul_conj {U V : Mat L} (h : V * U = 1) (M N : Mat L) :
    U * M * V * (U * N * V) = U * (M * N) * V := by
  simp only [← mul_assoc]
  rw [mul_assoc _ V U, h, mul_one]

private lemma quartic_integral {ι : R →+* L} (hi : Function.Injective ι)
    {Q : Mat R → Mat R} (hQ : IsPrincipal ι Q) (M N : Mat R) :
    100 * trace (Q M * Q M * (Q N * Q N)) =
      17 * trace (Q M * Q M) * trace (Q N * Q N) + 24 * trace (Q M * Q N) ^ 2 := by
  obtain ⟨U, V, _, h, hQ⟩ := hQ
  apply hi
  simp only [map_mul, map_ofNat, map_add, map_pow, trace_map, Matrix.map_mul,
    hQ, mul_conj h, trace_conj h]
  exact quartic _ _

private lemma pair_integral {ι : R →+* L} (hi : Function.Injective ι)
    {Q : Mat R → Mat R} (hQ : IsPrincipal ι Q) (M N : Mat R) :
    trace (Q M * Q N) = 20 * trace (Q M * N) := by
  obtain ⟨U, V, _, h, hQ⟩ := hQ
  apply hi
  simp only [map_mul, map_ofNat, trace_map, Matrix.map_mul, hQ, mul_conj h, trace_conj h]
  rw [pair]
  congr 1
  rw [← mul_assoc, ← mul_assoc, trace_mul_cycle, ← mul_assoc]

private lemma no_square_zero {ι : R →+* L} (hi : Function.Injective ι)
    {Q : Mat R → Mat R} (hQ : IsPrincipal ι Q) (red : R →+* k) (hc : (120 : k) ≠ 0)
    (M : Mat R) (hsq : (Q M).map red * (Q M).map red = 0) : (Q M).map red = 0 := by
  have h20 : (20 : k) ≠ 0 := by
    intro h
    exact hc ((show (120 : k) = 20 * 6 by norm_num).trans (by rw [h, zero_mul]))
  have h24 : (24 : k) ≠ 0 := by
    intro h
    exact hc ((show (120 : k) = 24 * 5 by norm_num).trans (by rw [h, zero_mul]))
  ext i j
  have h := congrArg red (quartic_integral hi hQ M (single j i 1))
  rw [pair_integral hi hQ M (single j i 1)] at h
  simp only [map_mul, map_ofNat, map_add, map_pow, trace_map, Matrix.map_mul,
    hsq, zero_mul, trace_zero, mul_zero, zero_add,
    trace_mul_single, MulOpposite.op_one, one_smul] at h
  simpa [sq, mul_eq_zero, h20, h24] using h.symm

/-- Contraction in arbitrary coordinates, using the trace-dual matrix units. -/
private def contract (P : Mat R → Mat R) (M : Mat R) : Mat R :=
  ∑ j : Fin 4, ∑ i : Fin 4, P (single i j 1) * M * single j i 1

private lemma sandwich (A M D : Mat L) :
    (∑ j : Fin 4, ∑ i : Fin 4, D j i • (A * M * single j i 1)) = A * M * D := by
  conv_rhs => arg 2; rw [matrix_eq_sum_single D]
  simp only [Finset.mul_sum, ← Matrix.mul_smul, smul_single, smul_eq_mul, mul_one]

private lemma coefficient (U V A : Mat L) (i j : Fin 4) :
    trace (V * single i j 1 * U * A) = (U * A * V) j i := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc,
    trace_single_mul, one_smul]

private lemma contract_map (ι : R →+* L) (U V : Mat L)
    {P : Mat R → Mat R} (hP : ∀ M, (P M).map ι = U * project (V * M.map ι * U) * V)
    (M : Mat R) :
    (contract P M).map ι = U * cas (V * M.map ι * U) * V := by
  change ι.mapMatrix (contract P M) = _
  simp only [contract, map_sum, RingHom.mapMatrix_apply, Matrix.map_mul, hP,
    map_single, map_one, project, coefficient, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Finset.sum_add_distrib, ← smul_smul,
    ← Finset.smul_sum, sandwich]
  simp only [cas, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]

private lemma map_scalar (f : R →+* L) (a : R) (M : Mat R) :
    f.mapMatrix (a • M) = (f a) • (f.mapMatrix M) := by
  ext
  simp

private lemma unchange {U V : Mat L} (h : V * U = 1) (X : Mat L) :
    V * (U * X * V) * U = X := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, one_mul, Matrix.mul_assoc, h, mul_one]

private lemma cas_integral {ι : R →+* L} (hi : Function.Injective ι)
    {P : Mat R → Mat R} (hP : IsPrincipal ι P) (M : Mat R) :
    contract P (contract P (contract P M)) - (5 : R) • contract P (contract P M) -
      (93 : R) • contract P M + (297 : R) • M = (288 * trace M) • (1 : Mat R) := by
  obtain ⟨U, V, hUV, hVU, hP⟩ := hP
  have inj : Function.Injective (fun X : Mat R => V * ι.mapMatrix X * U) := by
    intro X Y h
    have h' := congrArg (fun Z => U * Z * V) h
    simp only [unchange hUV] at h'
    exact Matrix.map_injective hi h'
  apply inj
  simp only [map_add, map_sub, map_scalar, map_one, map_mul, map_ofNat, trace_map]
  simp only [RingHom.mapMatrix_apply, contract_map ι U V hP, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, unchange hVU,
    Matrix.mul_one, hVU]
  simpa only [trace_conj hUV] using cas_identity (V * M.map ι * U)

private lemma contract_stable (red : R →+* k) (P : Mat R → Mat R) {B C : Mat k}
    (hex : ExactPair B C) (h : ∀ M, B * (P M).map red * C = 0) (X : Mat R)
    (hx : B * X.map red = 0) : B * (contract P X).map red = 0 := by
  obtain ⟨Y, hY⟩ := hex.2.2.2.2 _ hx
  change B * red.mapMatrix (contract P X) = 0
  simp only [contract, map_sum, RingHom.mapMatrix_apply, Matrix.map_mul, hY, Finset.mul_sum,
    ← mul_assoc, h, zero_mul, Finset.sum_const_zero]

private lemma no_kernel {ι : R →+* L} (hi : Function.Injective ι)
    {P : Mat R → Mat R} (hP : IsPrincipal ι P) (red : R →+* k) (hc : (120 : k) ≠ 0)
    (B : Mat k) (C : Mat R) (hex : ExactPair B (C.map red))
    (h : ∀ M, B * (P M).map red * C.map red = 0) : False := by
  have h288 : (288 : k) ≠ 0 := by
    intro hz
    apply pow_ne_zero 2 hc
    rw [show (120 : k) ^ 2 = 288 * 50 by norm_num, hz, zero_mul]
  apply hex.2.1
  ext i j
  let M := C * single j i 1
  have hm : B * M.map red = 0 := by
    rw [show M = C * single j i 1 from rfl, Matrix.map_mul, ← mul_assoc, hex.2.2.2.1, zero_mul]
  have step := contract_stable red P hex h
  have h₁ := step _ hm
  have h₂ := step _ h₁
  have h₃ := step _ h₂
  have hcub := congrArg (fun X => B * red.mapMatrix X) (cas_integral hi hP M)
  simp only [map_add, map_sub, map_scalar, map_one, map_mul, map_ofNat, trace_map] at hcub
  simp only [RingHom.mapMatrix_apply, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    hm, h₁, h₂, h₃, smul_zero, sub_zero, add_zero] at hcub
  have ht : trace (M.map red) = 0 := by
    by_contra hn
    apply hex.1
    ext a b
    have hEntry := congrArg (fun X : Mat k => X a b) hcub.symm
    simpa [h288, hn] using hEntry
  simpa [M, Matrix.map_mul, map_single, trace_mul_single] using ht

end Cubic

open Cubic

theorem thm_4_1_core_proof {R L k : Type*} [CommRing R] [Field L] [Field k]
    (ι : R →+* L) (red : R →+* k) (hi : Function.Injective ι) (hc : (120 : k) ≠ 0)
    (P Q : Mat R → Mat R) (hP : IsPrincipal ι P) (hQ : IsPrincipal ι Q)
    (B C : Mat R) (hex : ExactPair (B.map red) (C.map red)) :
    ¬ ∀ M, Q (B * M * C) = B * P M * C := by
  intro h
  apply no_kernel hi hP red hc (B.map red) C hex
  intro M
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← h]
  apply no_square_zero hi hQ red hc
  rw [h]
  simp only [Matrix.map_mul, ← mul_assoc]
  rw [mul_assoc _ (C.map red) (B.map red), hex.2.2.1, mul_zero, zero_mul, zero_mul]

end SerreUniformity
