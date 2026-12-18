-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SerreUniformity.Defs.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
The principal algebra on binary cubics, in the ordered basis
`x³, x²y, xy², y³`. Scaling the trace projector by 20 keeps its
coefficients integral. Only the generic fibre needs a change of basis.
-/

@[expose] public section

namespace SerreUniformity.Cubic
open Matrix

abbrev Mat (R : Type*) := Matrix (Fin 4) (Fin 4) R

variable {R L : Type*} [CommRing R] [Field L]

/-- The weight operator `H0`. -/
def weight : Mat R := H0 R

/-- The raising operator `X0`. -/
def raiseOp : Mat R := X0 R

/-- The lowering operator `Y0`. -/
def lowerOp : Mat R := Y0 R

/-- Twenty times the trace-orthogonal projector in the binary cubic basis. -/
def project (M : Mat R) : Mat R :=
  trace (M * weight) • weight +
  (2 * trace (M * lowerOp)) • raiseOp +
  (2 * trace (M * raiseOp)) • lowerOp

/-- After extension of scalars, the operator is the scaled trace projector
for a conjugate of the binary cubic algebra. -/
def IsPrincipal (ι : R →+* L) (P : Mat R → Mat R) : Prop :=
  ∃ U V : Mat L, U * V = 1 ∧ V * U = 1 ∧
    ∀ M, (P M).map ι = U * project (V * M.map ι * U) * V

/-- Over the residue field the image of C is the kernel of B, expressed
column by column. Both matrices must survive reduction. -/
def ExactPair (B C : Mat L) : Prop :=
  B ≠ 0 ∧ C ≠ 0 ∧ C * B = 0 ∧ B * C = 0 ∧
    ∀ M : Mat L, B * M = 0 → ∃ N : Mat L, M = C * N

end SerreUniformity.Cubic
