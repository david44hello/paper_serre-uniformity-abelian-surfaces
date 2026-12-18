-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SerreUniformity.Proofs.CubicPoles
public import SerreUniformity.Proofs.Cubic

/-!
# Frobenius transport obstruction

The common pole argument gives integral projectors. On each arrow we
apply Frobenius to the source coefficients, keeping the matrix argument
linear. This requires only the matrix-unit instances of transport.
-/

@[expose] public section

namespace SerreUniformity
namespace Cubic
open Matrix

variable {R L : Type*} [CommRing R] [Field L]

/-- A scaled principal projector in the basis specified by the columns of U
and the inverse change of basis V. -/
def model (U V : Mat L) : Mat L →ₗ[L] Mat L where
  toFun M := U * project (V * M * U) * V
  map_add' M N := by
    simp only [project, Matrix.add_mul, trace_add, mul_add, add_smul]
    ac_rfl
  map_smul' a M := by
    simp only [project, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
      smul_eq_mul, mul_left_comm (2 : L) a]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, smul_add, smul_add, smul_smul, smul_smul, smul_smul]

lemma model_apply (U V M : Mat L) : model U V M = U * project (V * M * U) * V := rfl

lemma map_project (ι : R →+* L) (M : Mat R) :
    (project M).map ι = project (M.map ι) := by
  have hh : (weight : Mat R).map ι = weight := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [weight, H0, map_ofNat]
  have hx : (raiseOp : Mat R).map ι = raiseOp := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [raiseOp, X0, map_ofNat]
  have hy : (lowerOp : Mat R).map ι = lowerOp := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lowerOp, Y0, map_ofNat]
  have ht (Z : Mat R) : ι (trace Z) = trace (Z.map ι) := by simp [trace]
  simp only [project, Matrix.map_add _ (map_add ι), base_smul, map_mul, map_ofNat,
    ht, Matrix.map_mul, hh, hx, hy]

lemma map_id_hom (M : Mat L) : M.map (RingHom.id L) = M := rfl

private lemma twist {ι : R →+* L} {φ : L →+* L} {p : ℕ} (hφ : ∀ x, φ (ι x) = ι (x ^ p))
    {P : Mat L →ₗ[L] Mat L} (hP : IsPrincipal (RingHom.id L) P)
    (h : ∀ M : Mat R, ∃ N : Mat R, P (M.map ι) = N.map ι) :
    ∃ S : Mat R → Mat R, IsPrincipal ι S ∧ ∀ M,
      (S M).map ι = ∑ a, ∑ b, ι (M a b) • (P (single a b 1)).map φ := by
  obtain ⟨U, V, huv, hvu, hp⟩ := hP
  choose D hD using h
  let A := fun a b => (D (single a b 1)).map (fun x => x ^ p)
  have hA (a b : Fin 4) : (A a b).map ι = (P (single a b 1)).map φ := by
    have he := hD (single a b 1)
    rw [map_single, map_one] at he
    rw [he]
    ext i j
    exact (hφ _).symm
  let S : Mat R → Mat R := fun M => ∑ a, ∑ b, M a b • A a b
  have hS (M : Mat R) :
      (S M).map ι = ∑ a, ∑ b, ι (M a b) • (P (single a b 1)).map φ := by
    simp only [S, base_sum, hA]
  refine ⟨S, ⟨U.map φ, V.map φ, ?_, ?_, ?_⟩, hS⟩
  · rw [← Matrix.map_mul, huv, Matrix.map_one _ (map_zero φ) (map_one φ)]
  · rw [← Matrix.map_mul, hvu, Matrix.map_one _ (map_zero φ) (map_one φ)]
  · intro M
    simp only [map_id_hom] at hp
    rw [hS, ← model_apply, expand]
    simp only [hp, Matrix.map_mul, map_project, map_single, map_one, model_apply]

private lemma one_arrow {ι : R →+* L} (hi : Function.Injective ι)
    {φ : L →+* L} {p : ℕ} (hφ : ∀ x, φ (ι x) = ι (x ^ p))
    {P Q : Mat L →ₗ[L] Mat L}
    (hP : IsPrincipal (RingHom.id L) P) (hQ : IsPrincipal (RingHom.id L) Q)
    (hp : ∀ M : Mat R, ∃ N : Mat R, P (M.map ι) = N.map ι)
    (hq : ∀ M : Mat R, ∃ N : Mat R, Q (M.map ι) = N.map ι)
    {B C : Mat R} (htr : ∀ M : Mat L, Q (B.map ι * M.map φ * C.map ι) =
      B.map ι * (P M).map φ * C.map ι) :
    ∃ S T : Mat R → Mat R, IsPrincipal ι S ∧ IsPrincipal ι T ∧
      ∀ M, T (B * M * C) = B * S M * C := by
  obtain ⟨S, hs, hs'⟩ := twist hφ hP hp
  choose T ht using hq
  refine ⟨S, T, hs, ?_, ?_⟩
  · obtain ⟨U, V, h₁, h₂, hq'⟩ := hQ
    refine ⟨U, V, h₁, h₂, fun M => ?_⟩
    simpa only [map_id_hom, ht] using hq' (M.map ι)
  · intro M
    have hu (a b : Fin 4) := htr (single a b 1)
    simp only [map_single, map_one] at hu
    apply Matrix.map_injective hi
    dsimp only
    rw [← ht, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, hs']
    conv_lhs => rw [matrix_eq_sum_single (M.map ι)]
    have he (a b : Fin 4) (r : L) : single a b r = r • single a b (1 : L) := by
      rw [smul_single, smul_eq_mul, mul_one]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum, Matrix.map_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [he a b (ι (M a b)), Matrix.mul_smul, Matrix.smul_mul, map_smul, hu,
      Matrix.mul_smul, Matrix.smul_mul]

end Cubic

open Cubic

theorem thm_4_1_transport_proof {R L k I : Type*} [CommRing R] [Field L] [Field k]
    [Finite I] [Nonempty I] (ι : R →+* L) (red : R →+* k) (hi : Function.Injective ι)
    (hc : (120 : k) ≠ 0) (u : R) (hu : u ≠ 0) (hred : ∀ x, red x = 0 ↔ u ∣ x)
    (p e : ℕ) (he : 0 < e) (hp : 2 * e + 1 < p)
    (φ : L →+* L) (hφ : ∀ x, φ (ι x) = ι (x ^ p))
    (next : I → I) (P : I → Cubic.Mat L →ₗ[L] Cubic.Mat L)
    (hP : ∀ i, Cubic.IsPrincipal (RingHom.id L) (P i))
    (hden : ∀ i, Cubic.DefinedAway ι u (P i))
    (B C : I → Cubic.Mat R) (hBC : ∀ i, Cubic.SmithPair (u ^ e) (B i) (C i)) :
    ¬ ∀ i (M : Cubic.Mat L), P (next i) ((B i).map ι * M.map φ * (C i).map ι) =
      (B i).map ι * (P i M).map φ * (C i).map ι := by
  intro htr
  have hint := integral ι red hi u hu hred p e hp φ hφ next P hden B C hBC htr
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨S, T, hS, hT, heq⟩ :=
    one_arrow hi hφ (hP i) (hP (next i)) (hint i) (hint (next i)) (htr i)
  have ht : red (u ^ e) = 0 := by
    rw [map_pow, (hred u).mpr (dvd_refl u), zero_pow he.ne']
  exact thm_4_1_core_proof ι red hi hc S T hS hT (B i) (C i) ((hBC i).exact red ht) heq

end SerreUniformity
