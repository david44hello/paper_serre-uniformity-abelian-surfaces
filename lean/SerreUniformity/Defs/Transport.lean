-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SerreUniformity.Defs.Cubic

@[expose] public section

namespace SerreUniformity.Cubic
open Matrix

variable {R L : Type*} [CommRing R] [Field L]

/-- Smith form with two unit entries and two entries equal to t,
together with the complementary form of the scaled inverse. -/
def SmithPair (t : R) (B C : Mat R) : Prop :=
  ∃ U V : (Mat R)ˣ,
    B = ↑U * diagonal ![1, 1, t, t] * ↑V ∧
    C = ↑V⁻¹ * diagonal ![t, t, 1, 1] * ↑U⁻¹

/-- Each projector coefficient belongs to the subring obtained
from R by inverting u. No bound on pole orders is imposed. -/
def DefinedAway (ι : R →+* L) (u : R) (P : Mat L → Mat L) : Prop :=
  ∀ a b c d : Fin 4, ∃ n : ℕ, ∃ r : R,
    ι u ^ n * P (single a b 1) c d = ι r

end SerreUniformity.Cubic
