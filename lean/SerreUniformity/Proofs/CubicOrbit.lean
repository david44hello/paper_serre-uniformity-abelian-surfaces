-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SerreUniformity.Defs.Transport
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Minpoly.Basic

/-! # Finite family of conjugate constant frames -/

@[expose] public section

namespace SerreUniformity.Cubic
open Matrix

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]

/-- Each entry ranges over roots of its own minimal polynomial. -/
theorem finite_frames [Algebra.IsAlgebraic (ZMod p) K] (U : GL (Fin 4) K) :
    (Set.range (fun τ : K →ₐ[ZMod p] K => GeneralLinearGroup.map τ.toRingHom U)).Finite := by
  let roots := fun i j : Fin 4 => (minpoly (ZMod p) ((U : Mat K) i j)).rootSet K
  have hr : ∀ i j, (roots i j).Finite := fun _ _ => Polynomial.rootSet_finite _ _
  let read := fun V : GL (Fin 4) K => fun i j => (V : Mat K) i j
  refine Set.Finite.of_injOn (f := read) ?_ ?_
    (Set.Finite.pi (fun i => Set.Finite.pi (hr i)))
  · rintro _ ⟨τ, rfl⟩ i _ j _
    change τ ((U : Mat K) i j) ∈ (minpoly (ZMod p) ((U : Mat K) i j)).rootSet K
    rw [Polynomial.mem_rootSet, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), rfl⟩
  · intro V _ W _ h
    exact GeneralLinearGroup.ext (fun i j => congrFun (congrFun h i) j)

def primeFrob (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra (ZMod p) K]
    [CharP K p] : K →ₐ[ZMod p] K :=
  { frobenius K p with
    commutes' := by
      intro x
      have hh : (frobenius K p).comp (algebraMap (ZMod p) K) = algebraMap (ZMod p) K :=
        Subsingleton.elim _ _
      exact DFunLike.congr_fun hh x }

end SerreUniformity.Cubic
