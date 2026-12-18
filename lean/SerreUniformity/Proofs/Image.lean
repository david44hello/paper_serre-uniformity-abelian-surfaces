-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SerreUniformity.Proofs.CubicDescent

/-!
# Image exclusion from the matrix comparison in Lemma 4.3

The following dictionary uses the transpose of the solution-row matrix,
so that the group acts on the right via the original representation.

* `p` is the residue characteristic and `e` the absolute ramification index.
* `R` is the power series ring over the algebraic closure of the residue field.
* `L` is a separable closure of the corresponding Laurent series field,
  with the original separable closure embedded after extending constants.
* `ι` embeds R in L, `u` is the variable and `red` takes the constant term in `k`.
* `κ` embeds the algebraic closure of the prime field as constants.
* `Γ` is the absolute Galois group of the Laurent series field with extended constants.
* `σ` acts on L and fixes R. The scalar fixed-field assertion `hfix` puts
  invariant entries in R with u inverted.
* `C` is the transpose of the Frobenius matrix of Lemma 4.3.
* `B` is its inverse scaled by u to the power e. The two pairs of Smith
  basis vectors are interchanged to give the order in `SmithPair`.
* `A` is the transpose of the matrix whose rows are the solution forms.
* `ρ` is the residual action on the space of solutions, restricted to Γ.
* `hF` is the Frobenius equation for the solutions in column notation.
* `hG` expresses Galois equivariance in the chosen solution basis.

If the full image normalized a principal algebra, its restriction would
normalize the same algebra. Thus the restricted image suffices.
-/

@[expose] public section

namespace SerreUniformity
open Matrix Cubic

theorem thm_4_1_image_proof {R L k Γ : Type*} [CommRing R] [Field L] [Field k] [Group Γ]
    (p e : ℕ) [Fact p.Prime] [CharP L p] (he : 0 < e) (hp : 2 * e + 1 < p)
    (ι : R →+* L) (red : R →+* k) (hi : Function.Injective ι) (hc : (120 : k) ≠ 0)
    (u : R) (hu : u ≠ 0) (hred : ∀ x, red x = 0 ↔ u ∣ x)
    (κ : AlgebraicClosure (ZMod p) →+* R)
    (σ : Γ → L →+* L) (hσ : ∀ g x, σ g (ι x) = ι x)
    (hfix : ∀ x, (∀ g, σ g x = x) → ∃ n : ℕ, ∃ r : R, ι u ^ n * x = ι r)
    (B C : Cubic.Mat R) (hBC : Cubic.SmithPair (u ^ e) B C)
    (A : GL (Fin 4) L) (ρ : Γ →* GL (Fin 4) (ZMod p))
    (hF : (A : Cubic.Mat L).map (frobenius L p) = C.map ι * (A : Cubic.Mat L))
    (hG : ∀ g, (A : Cubic.Mat L).map (σ g) = (A : Cubic.Mat L) *
      (ρ g : Cubic.Mat (ZMod p)).map ((ι.comp κ).comp (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))) :
    ¬ NormalizesPrincipalSl2 ρ.range := by
  rintro ⟨U, hn⟩
  let K := AlgebraicClosure (ZMod p)
  let F := frobenius L p
  let f := ι.comp κ
  let J := Set.range (fun τ : K →ₐ[ZMod p] K => GeneralLinearGroup.map τ.toRingHom U)
  have : Finite J := finite_frames (p := p) U
  have : Nonempty J := ⟨⟨U, AlgHom.id _ _, rfl⟩⟩
  let next : J → J := fun i => ⟨GeneralLinearGroup.map (frobenius K p) i.val, by
    obtain ⟨τ, hτ⟩ := i.property
    exact ⟨(primeFrob p K).comp τ, by rw [← hτ]; rfl⟩⟩
  let T : J → GL (Fin 4) L := fun i => A * GeneralLinearGroup.map f i.val
  have h20 : (20 : K) ≠ 0 := by
    intro hz
    have hr := congrArg (red.comp κ) hz
    rw [map_ofNat, map_zero] at hr
    apply hc
    rw [show (120 : k) = 20 * 6 by norm_num, hr, zero_mul]
  have hd (i : J) : DefinedAway ι u (frame (T i)) := by
    obtain ⟨τ, hτ⟩ := i.property
    dsimp only [T]
    rw [← hτ]
    exact descend ι κ u h20 σ hσ hfix A ρ hG U hn τ
  have hFrob (i : J) : (T i : Mat L).map F = C.map ι * (T (next i) : Mat L) := by
    have hcomm : F.comp f = f.comp (frobenius K p) :=
      RingHom.ext (fun x => (map_pow f x p).symm)
    change ((A : Mat L) * (i.val : Mat K).map f).map F =
      C.map ι * ((A : Mat L) * (i.val : Mat K).map (f.comp (frobenius K p)))
    rw [Matrix.map_mul, hF, mul_assoc, ← hcomm]
    rfl
  apply thm_4_1_transport_proof ι red hi hc u hu hred p e he hp F
    (fun x => (map_pow ι x p).symm) next (fun i => frame (T i))
    (fun i => frame_principal (T i)) hd (fun _ => B) (fun _ => C) (fun _ => hBC)
  exact fun i => frame_transport ι F (T i) (T (next i)) hBC (hFrob i)

end SerreUniformity
