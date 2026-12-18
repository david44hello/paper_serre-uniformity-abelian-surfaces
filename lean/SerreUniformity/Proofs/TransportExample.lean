-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SerreUniformity.Proofs.Transport
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Localization.FractionRing

/-! # A single-component example for the transport obstruction -/

@[expose] public section

namespace SerreUniformity.Cubic

open Matrix Polynomial

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The input data exist over the polynomial ring in characteristic eleven.
We take the standard principal projector and Smith exponents 0, 0, 1, 1. -/
theorem transport_example :
    let R := Polynomial (ZMod 11)
    let L := FractionRing R
    let ι := algebraMap R L
    let u : R := X
    let red : R →+* ZMod 11 := constantCoeff
    let P : Unit → Mat L →ₗ[L] Mat L := fun _ => model 1 1
    let B : Unit → Mat R := fun _ => diagonal ![1, 1, u, u]
    let C : Unit → Mat R := fun _ => diagonal ![u, u, 1, 1]
    Function.Injective ι ∧ (120 : ZMod 11) ≠ 0 ∧ u ≠ 0 ∧
    (∀ x, red x = 0 ↔ u ∣ x) ∧ 0 < (1 : ℕ) ∧ 2 * 1 + 1 < (11 : ℕ) ∧
    (∃ φ : L →+* L, ∀ x, φ (ι x) = ι (x ^ 11)) ∧
    (∀ i, IsPrincipal (RingHom.id L) (P i)) ∧ (∀ i, DefinedAway ι u (P i)) ∧
    (∀ i, SmithPair (u ^ 1) (B i) (C i)) := by
  intro R L ι u red P B C
  refine ⟨IsFractionRing.injective R L, by decide, X_ne_zero, ?_, Nat.zero_lt_one,
    by decide, ?_, ?_, ?_, ?_⟩
  · intro x
    exact X_dvd_iff.symm
  · have : CharP R 11 := charP_of_injective_ringHom (Polynomial.C_injective (R := ZMod 11)) 11
    exact ⟨frobenius L 11, fun x => (map_pow ι x 11).symm⟩
  · intro i
    exact ⟨1, 1, one_mul _, one_mul _, fun M => rfl⟩
  · intro i a b c d
    refine ⟨0, project (single a b (1 : R)) c d, ?_⟩
    have h := congrArg (fun A : Mat L => A c d) (map_project ι (single a b 1))
    simpa [P, model_apply, map_single] using h.symm
  · intro i
    exact ⟨1, 1, by simp [B], by simp [C]⟩

end SerreUniformity.Cubic
