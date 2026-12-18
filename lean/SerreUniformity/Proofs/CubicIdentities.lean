-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SerreUniformity.Defs.Cubic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Two integral identities for binary cubics

The quartic trace identity detects square-zero operators in the image
of the projector. The Casimir identity replaces an irreducibility
argument on the special fibre. Both are polynomial identities in the
entries, so neither requires a choice of integral principal basis.
-/

@[expose] public section

namespace SerreUniformity.Cubic
open Matrix

variable {R : Type*} [CommRing R]

private def elem (a b c : R) : Mat R :=
  a • weight + b • raiseOp + c • lowerOp

set_option maxHeartbeats 1200000 in
private lemma quartic_aux (a b c d e f : R) :
    let X := elem a b c
    let Y := elem d e f
    100 * trace (X * X * (Y * Y)) =
      17 * trace (X * X) * trace (Y * Y) + 24 * trace (X * Y) ^ 2 := by
  simp [elem, trace, Fin.sum_univ_four, weight, raiseOp, lowerOp, H0, X0, Y0]
  ring

lemma quartic (M N : Mat R) :
    100 * trace (project M * project M * (project N * project N)) =
      17 * trace (project M * project M) * trace (project N * project N) +
        24 * trace (project M * project N) ^ 2 :=
  quartic_aux (trace (M * weight)) (2 * trace (M * lowerOp)) (2 * trace (M * raiseOp))
    (trace (N * weight)) (2 * trace (N * lowerOp)) (2 * trace (N * raiseOp))

private lemma pair_aux (a b c : R) (M : Mat R) :
    trace (elem a b c * project M) = 20 * trace (elem a b c * M) := by
  simp [elem, project, trace, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_four, weight, raiseOp, lowerOp, H0, X0, Y0]
  ring

lemma pair (M N : Mat R) :
    trace (project M * project N) = 20 * trace (project M * N) :=
  pair_aux (trace (M * weight)) (2 * trace (M * lowerOp)) (2 * trace (M * raiseOp)) N

/-- The tensor of the trace projector, contracted with the middle matrix. -/
def cas (M : Mat R) : Mat R :=
  weight * M * weight +
  (2 : R) • (raiseOp * M * lowerOp) +
  (2 : R) • (lowerOp * M * raiseOp)

private def formula (M : Mat R) : Mat R :=
  !![9 * M 0 0 + 6 * M 1 1, 3 * M 0 1 + 4 * M 1 2, -3 * M 0 2 + 2 * M 1 3, -9 * M 0 3;
     3 * M 1 0 + 12 * M 2 1, M 1 1 + 8 * M 2 2 + 6 * M 0 0, -M 1 2 + 4 * M 2 3 + 12 * M 0 1,
       -3 * M 1 3 + 18 * M 0 2;
     -3 * M 2 0 + 18 * M 3 1, -M 2 1 + 12 * M 3 2 + 4 * M 1 0, M 2 2 + 6 * M 3 3 + 8 * M 1 1,
       3 * M 2 3 + 12 * M 1 2;
     -9 * M 3 0, -3 * M 3 1 + 2 * M 2 0, 3 * M 3 2 + 4 * M 2 1, 9 * M 3 3 + 6 * M 2 2]

set_option maxHeartbeats 1000000 in
private lemma cas_formula (M : Mat R) : cas M = formula M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [cas, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four] <;>
    simp [formula, weight, raiseOp, lowerOp, H0, X0, Y0] <;> ring

set_option maxHeartbeats 1200000 in
/-- The eigenvalues of this normalization are 15, 11, 3, -9.
The displayed polynomial annihilates the last three summands. -/
lemma cas_identity (M : Mat R) :
    cas (cas (cas M)) - (5 : R) • cas (cas M) - (93 : R) • cas M + (297 : R) • M =
    (288 * trace M) • (1 : Mat R) := by
  simp only [cas_formula]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [formula, trace, Fin.sum_univ_four] <;> ring

end SerreUniformity.Cubic
