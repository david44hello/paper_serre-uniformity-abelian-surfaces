-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SerreUniformity.Proofs.Transport
import Mathlib.Tactic.NormNum

/-! # Invariance of the scaled trace projector under the normalizer -/

@[expose] public section

namespace SerreUniformity.Cubic
open Matrix

variable {K L : Type*} [Field K] [Field L]

private lemma weight_mem : (weight : Mat K) ∈ principalSl2 K :=
  Submodule.subset_span (by simp [weight])

private lemma raise_mem : (raiseOp : Mat K) ∈ principalSl2 K :=
  Submodule.subset_span (by simp [raiseOp])

private lemma lower_mem : (lowerOp : Mat K) ∈ principalSl2 K :=
  Submodule.subset_span (by simp [lowerOp])

lemma project_mem (M : Mat K) : project M ∈ principalSl2 K :=
  (principalSl2 K).add_mem ((principalSl2 K).add_mem
    ((principalSl2 K).smul_mem _ weight_mem) ((principalSl2 K).smul_mem _ raise_mem))
    ((principalSl2 K).smul_mem _ lower_mem)

private lemma project_on {X : Mat K} (hX : X ∈ principalSl2 K) :
    project X = (20 : K) • X := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;>
      norm_num [project, weight, raiseOp, lowerOp, H0, X0, Y0, trace, Fin.sum_univ_four]
  | zero => simp [project]
  | add x y _ _ hx hy =>
    have h := (model 1 1).map_add x y
    simpa [model_apply, hx, hy, smul_add] using h
  | smul r x _ hx =>
    have h := (model 1 1).map_smul r x
    simpa only [model_apply, one_mul, mul_one, hx, smul_comm r (20 : K)] using h

private lemma self_adjoint (M X : Mat K) :
    trace (project M * X) = trace (M * project X) := by
  simp only [project, Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
    trace_smul, trace_add, smul_eq_mul, trace_mul_comm weight X, trace_mul_comm raiseOp X,
    trace_mul_comm lowerOp X]
  ring

/-- Conjugating the scaled projector by an element of the normalizer
gives the same operator. -/
lemma invariant (h20 : (20 : K) ≠ 0) (S : GL (Fin 4) K)
    (hS : NormalizesStd S) (hSi : NormalizesStd S⁻¹) (M : Mat K) :
    model (S : Mat K) ((S⁻¹ : GL (Fin 4) K) : Mat K) M = project M := by
  let Y := model (S : Mat K) ((S⁻¹ : GL (Fin 4) K) : Mat K) M
  have hY : Y ∈ principalSl2 K :=
    hS _ (project_mem (((S⁻¹ : GL (Fin 4) K) : Mat K) * M * (S : Mat K)))
  have hT (X : Mat K) (hx : X ∈ principalSl2 K) :
      trace (Y * X) = 20 * trace (M * X) := by
    have hX := hSi X hx
    rw [inv_inv] at hX
    have hcyc (N : Mat K) :
        trace ((S : Mat K) * N * (↑(S⁻¹) : Mat K) * X) =
          trace (N * ((↑(S⁻¹) : Mat K) * X * (S : Mat K))) := by
      rw [← mul_assoc N, ← mul_assoc N, trace_mul_cycle (N * _) X (S : Mat K), ← mul_assoc]
    unfold Y
    rw [model_apply]
    rw [hcyc, self_adjoint, project_on hX, Matrix.mul_smul, trace_smul, smul_eq_mul]
    simp only [← mul_assoc]
    rw [mul_assoc _ (S : Mat K) (↑(S⁻¹) : Mat K), Units.mul_inv, mul_one,
      mul_assoc (↑(S⁻¹) : Mat K) M X, trace_units_conj']
  have hEq : (20 : K) • Y = (20 : K) • project M := by
    rw [← project_on hY]
    simp only [project, hT _ weight_mem, hT _ raise_mem, hT _ lower_mem,
      smul_add, smul_smul, mul_left_comm (2 : K) 20]
  ext i j
  exact mul_left_cancel₀ h20 (congrArg (fun X : Mat K => X i j) hEq)

abbrev frame (U : GL (Fin 4) K) := model (U : Mat K) (↑(U⁻¹) : Mat K)

lemma frame_apply (U : GL (Fin 4) K) (M : Mat K) :
    frame U M = (U : Mat K) * project ((↑(U⁻¹) : Mat K) * M * (U : Mat K)) * (↑(U⁻¹) : Mat K) := rfl

lemma frame_product (U V : GL (Fin 4) K) (M : Mat K) :
    frame (U * V) M = ↑U * frame V (↑U⁻¹ * M * ↑U) * ↑U⁻¹ := by
  simp only [frame_apply, _root_.mul_inv_rev, GeneralLinearGroup.coe_mul, mul_assoc]

lemma frame_map (f : K →+* L) (U : GL (Fin 4) K) (M : Mat K) :
    (frame U M).map f = frame (GeneralLinearGroup.map f U) (M.map f) := by
  rw [frame_apply, frame_apply, ← map_inv]
  simp only [Matrix.map_mul, map_project]
  rfl

lemma fixed_frame (h20 : (20 : K) ≠ 0) (S : GL (Fin 4) K)
    (hS : NormalizesStd S) (hSi : NormalizesStd S⁻¹)
    (f : K →+* L) (M : Mat L) : frame (GeneralLinearGroup.map f S) M = project M := by
  have h (a b : Fin 4) : frame (GeneralLinearGroup.map f S) (single a b 1) =
      frame (1 : GL (Fin 4) L) (single a b 1) := by
    have hh := congrArg (fun X : Mat K => X.map f) (invariant h20 S hS hSi (single a b 1))
    change (frame S (single a b 1)).map f = (project (single a b 1)).map f at hh
    rw [frame_map, map_project, map_single, map_one] at hh
    simpa only [frame_apply, inv_one, Units.val_one, one_mul, mul_one] using hh
  have h' := expand (frame (GeneralLinearGroup.map f S)) M (RingHom.id L)
  rw [map_id_hom] at h'
  simp only [h] at h'
  rw [h', ← expand, map_id_hom]
  simp only [frame_apply, inv_one, Units.val_one, one_mul, mul_one]

end SerreUniformity.Cubic
