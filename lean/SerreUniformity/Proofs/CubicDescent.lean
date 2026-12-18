-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SerreUniformity.Proofs.CubicInvariant
public import SerreUniformity.Proofs.CubicOrbit

/-!
# From a solution matrix to descended projectors

In column notation let A be the transpose of the matrix of solution
rows. Multiplication on the right by a constant matrix U chooses the
principal algebra. The action on A U is by a normalizer on the right,
so the corresponding projector descends. Frobenius multiplies A by C
on the left, and sends U to the next constant conjugate.
-/

@[expose] public section

namespace SerreUniformity.Cubic
open Matrix

variable {R K L Γ : Type*} [CommRing R] [Field K] [Field L] [Group Γ]

lemma frame_principal (T : GL (Fin 4) L) :
    IsPrincipal (RingHom.id L) (frame T) :=
  ⟨T, (↑(T⁻¹) : Mat L), Units.mul_inv _, Units.inv_mul _, fun _ => rfl⟩

lemma gl_val (f : K →+* L) (U : GL (Fin 4) K) :
    (GeneralLinearGroup.map f U : Mat L) = (U : Mat K).map f := rfl

private lemma frame_action (S : GL (Fin 4) K) (h20 : (20 : K) ≠ 0)
    (hS : NormalizesStd S) (hSi : NormalizesStd S⁻¹)
    (T : GL (Fin 4) L) (f : K →+* L) (σ : L →+* L)
    (he : GeneralLinearGroup.map σ T = T * GeneralLinearGroup.map f S)
    (a b : Fin 4) :
    (frame T (single a b 1)).map σ = frame T (single a b 1) := by
  rw [frame_map, map_single, map_one, he, frame_product, fixed_frame h20 S hS hSi f]
  rfl

private lemma change_constants {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    (ι : R →+* L) (κ : K →+* R)
    (σ : L →+* L) (hσ : ∀ x, σ (ι x) = ι x) (τ : K →ₐ[ZMod p] K)
    (A : GL (Fin 4) L) (U : GL (Fin 4) K) (g : GL (Fin 4) (ZMod p))
    (hG : (A : Mat L).map σ = (A : Mat L) *
      (g : Mat (ZMod p)).map ((ι.comp κ).comp (algebraMap (ZMod p) K))) :
    let T := A * GeneralLinearGroup.map ((ι.comp κ).comp τ.toRingHom) U
    GeneralLinearGroup.map σ T = T * GeneralLinearGroup.map ((ι.comp κ).comp τ.toRingHom)
      (U⁻¹ * GeneralLinearGroup.map (algebraMap (ZMod p) K) g * U) := by
  let f := (ι.comp κ).comp τ.toRingHom
  have hfix : σ.comp f = f := RingHom.ext (fun x => hσ _)
  have hconst : f.comp (algebraMap (ZMod p) K) = (ι.comp κ).comp (algebraMap (ZMod p) K) :=
    RingHom.ext (fun x => congrArg (ι.comp κ) (τ.commutes x))
  have hA : GeneralLinearGroup.map σ A = A *
      GeneralLinearGroup.map f (GeneralLinearGroup.map (algebraMap (ZMod p) K) g) := by
    apply Units.ext
    change (A : Mat L).map σ = (A : Mat L) *
      (g : Mat (ZMod p)).map (f.comp (algebraMap (ZMod p) K))
    rw [hconst, hG]
  have hU : GeneralLinearGroup.map σ (GeneralLinearGroup.map f U) =
      GeneralLinearGroup.map f U := by
    change GeneralLinearGroup.map (σ.comp f) U = _
    rw [hfix]
  dsimp only
  rw [map_mul, hA, hU, map_mul, map_mul, map_inv]
  simp only [← mul_assoc, mul_inv_cancel_right, f]

lemma descend {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    (ι : R →+* L) (κ : K →+* R) (u : R) (h20 : (20 : K) ≠ 0)
    (σ : Γ → L →+* L) (hσ : ∀ g x, σ g (ι x) = ι x)
    (hfix : ∀ x, (∀ g, σ g x = x) → ∃ n : ℕ, ∃ r : R, ι u ^ n * x = ι r)
    (A : GL (Fin 4) L) (ρ : Γ →* GL (Fin 4) (ZMod p))
    (hG : ∀ g, (A : Mat L).map (σ g) = (A : Mat L) *
      (ρ g : Mat (ZMod p)).map ((ι.comp κ).comp (algebraMap (ZMod p) K)))
    (U : GL (Fin 4) K)
    (hn : ∀ g ∈ ρ.range, NormalizesStd (U⁻¹ * GeneralLinearGroup.map
      (algebraMap (ZMod p) K) g * U)) (τ : K →ₐ[ZMod p] K) :
    DefinedAway ι u (frame (A * GeneralLinearGroup.map (ι.comp κ)
      (GeneralLinearGroup.map τ.toRingHom U))) := by
  intro a b c d
  apply hfix
  intro g
  have h₁ := hn (ρ g) ⟨g, rfl⟩
  have h₂ : NormalizesStd (U⁻¹ * GeneralLinearGroup.map (algebraMap (ZMod p) K) (ρ g) * U)⁻¹ := by
    simpa only [_root_.mul_inv_rev, inv_inv, map_inv, mul_assoc] using hn (ρ g⁻¹) ⟨g⁻¹, rfl⟩
  have hc := change_constants ι κ (σ g) (hσ g) τ A U (ρ g) (hG g)
  exact congrArg (fun M : Mat L => M c d) (frame_action _ h20 h₁ h₂ _ _ _ hc a b)

private lemma scaled_conj (D E : Mat L) (V W : GL (Fin 4) L) (t : L)
    (h : D * E = t • (1 : Mat L)) (he : E * (W : Mat L) = (V : Mat L)) (M : Mat L) :
    frame W (D * M * E) = D * frame V M * E := by
  have hDV : D * (V : Mat L) = t • (W : Mat L) := by
    rw [← he, ← mul_assoc, h, Matrix.smul_mul, one_mul]
  have hinv : (↑(V⁻¹) : Mat L) * E = (↑(W⁻¹) : Mat L) := by
    calc
      _ = ((↑(V⁻¹) : Mat L) * E) * ↑W * ↑(W⁻¹) := by
        rw [mul_assoc _ (W : Mat L), Units.mul_inv, mul_one]
      _ = _ := by rw [mul_assoc _ E, he, Units.inv_mul, one_mul]
  have hD : D = t • ((W : Mat L) * (↑(V⁻¹) : Mat L)) := by
    rw [← Matrix.smul_mul, ← hDV, mul_assoc, Units.mul_inv, mul_one]
  have hE : E = (V : Mat L) * (↑(W⁻¹) : Mat L) := by
    rw [← hinv, Units.mul_inv_cancel_left]
  rw [hD, hE]
  simp only [Matrix.smul_mul, map_smul]
  rw [frame_apply, frame_apply]
  simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]

lemma frame_transport (ι : R →+* L) (φ : L →+* L) (V W : GL (Fin 4) L)
    {B C : Mat R} {t : R} (hs : SmithPair t B C)
    (he : (V : Mat L).map φ = C.map ι * (W : Mat L)) (M : Mat L) :
    frame W (B.map ι * M.map φ * C.map ι) =
      B.map ι * (frame V M).map φ * C.map ι := by
  rw [frame_map]
  apply scaled_conj _ _ _ _ (ι t) _ he.symm
  rw [← Matrix.map_mul, hs.products.2, base_smul, Matrix.map_one _ (map_zero ι) (map_one ι)]

end SerreUniformity.Cubic
