-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SerreUniformity.Proofs.TransportExample

/-! # The hypotheses of the transport obstruction can all hold

The example over the polynomial ring in characteristic eleven, restated as an existence statement
that mentions only the definitions of the library. -/

@[expose] public section

namespace SerreUniformity

open Matrix

theorem thm_4_1_transport_consistent_proof :
    ∃ (R L : Type) (_ : CommRing R) (_ : Field L) (ι : R →+* L) (red : R →+* ZMod 11) (u : R)
      (φ : L →+* L) (P : Unit → Cubic.Mat L →ₗ[L] Cubic.Mat L) (B C : Unit → Cubic.Mat R),
      Function.Injective ι ∧ (120 : ZMod 11) ≠ 0 ∧ u ≠ 0 ∧ (∀ x, red x = 0 ↔ u ∣ x) ∧
      2 * 1 + 1 < 11 ∧ (∀ x, φ (ι x) = ι (x ^ 11)) ∧
      (∀ i, Cubic.IsPrincipal (RingHom.id L) (P i)) ∧ (∀ i, Cubic.DefinedAway ι u (P i)) ∧
      (∀ i, Cubic.SmithPair (u ^ 1) (B i) (C i)) := by
  have h := Cubic.transport_example
  dsimp only at h
  obtain ⟨hi, hc, hu, hred, -, hp, ⟨φ, hφ⟩, hP, hden, hBC⟩ := h
  exact ⟨_, _, inferInstance, inferInstance, _, _, _, φ, _, _, _, hi, hc, hu, hred, hp, hφ, hP,
    hden, hBC⟩

end SerreUniformity
