-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Index

/-!
# Basic definitions

Matrices act on column vectors. `R⁴` carries the standard alternating form with Gram matrix `J4`;
a matrix `g` is a symplectic similitude with multiplier `μ` when `gᵀ J4 g = μ J4`, and symplectic when
`μ = 1`. These are the groups `GSp₄` and `Sp₄` of the paper (any two nondegenerate alternating forms
on a four-dimensional space are equivalent, so the choice of `J4` is a choice of basis).

`sym3 g` is the matrix of the symmetric cube of a `2 × 2` matrix `g` on binary cubics, in the monomial
basis `x³, x²y, xy², y³`: the matrix `g` acts on linear forms by `x ↦ g₀₀ x + g₁₀ y`,
`y ↦ g₀₁ x + g₁₁ y`. The matrices `H0`, `X0`, `Y0` are the images of the standard triple
`h = diag(1,-1)`, `e = E₀₁`, `f = E₁₀` of `𝔰𝔩₂` acting on binary cubics in the same basis, and
`principalSl2 K` is their span: the standard principal `𝔰𝔩₂` in `4 × 4` matrices.

The alternatives of the paper's classification lemma (Lemma 2.7 (i)-(v)) are spelled out for a
subgroup of `GL₄`.
-/

@[expose] public section

open Matrix

namespace SerreUniformity

/-- Gram matrix of the standard alternating form `x₀y₂ + x₁y₃ - x₂y₀ - x₃y₁` on `R⁴`. -/
def J4 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]

/-- `g` is a symplectic similitude of `J4` with multiplier `μ`: `gᵀ J4 g = μ J4`. -/
def IsSimilitudeWith {R : Type*} [CommRing R] (g : Matrix (Fin 4) (Fin 4) R) (μ : R) : Prop :=
  gᵀ * J4 R * g = μ • J4 R

/-- `g ∈ GSp₄(K)`. -/
def IsSimilitude {K : Type*} [Field K] (g : GL (Fin 4) K) : Prop :=
  ∃ μ : K, IsSimilitudeWith (g : Matrix (Fin 4) (Fin 4) K) μ

/-- `g ∈ Sp₄(K)`. -/
def IsSymplectic {K : Type*} [Field K] (g : GL (Fin 4) K) : Prop :=
  IsSimilitudeWith (g : Matrix (Fin 4) (Fin 4) K) 1

/-- A square matrix is a scalar matrix. -/
def IsScalar {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (T : Matrix n n K) : Prop :=
  ∃ c : K, T = c • (1 : Matrix n n K)

/-- `H` stabilizes a subspace `0 ≠ W ≠ K⁴`. -/
def StabilizesProperSubspace {K : Type*} [Field K] (H : Subgroup (GL (Fin 4) K)) : Prop :=
  ∃ W : Submodule K (Fin 4 → K), W ≠ ⊥ ∧ W ≠ ⊤ ∧
    ∀ h ∈ H, ∀ w ∈ W, (h : Matrix (Fin 4) (Fin 4) K) *ᵥ w ∈ W

/-- `H` commutes with a non-scalar `K`-linear endomorphism of `K⁴`. -/
def HasNonscalarCommutant {K : Type*} [Field K] (H : Subgroup (GL (Fin 4) K)) : Prop :=
  ∃ T : Matrix (Fin 4) (Fin 4) K, ¬ IsScalar T ∧
    ∀ h ∈ H, (h : Matrix (Fin 4) (Fin 4) K) * T = T * (h : Matrix (Fin 4) (Fin 4) K)

/-- `H` acts irreducibly on `K⁴` and its commutant is the scalars. -/
def IrreducibleScalarCommutant {K : Type*} [Field K] (H : Subgroup (GL (Fin 4) K)) : Prop :=
  ¬ StabilizesProperSubspace H ∧ ¬ HasNonscalarCommutant H

/-- The symmetric cube of a `2 × 2` matrix, acting on binary cubics in the basis
`x³, x²y, xy², y³`. Column `k` lists the coefficients of `(a x + c y)^(3-k) (b x + d y)^k`. -/
def sym3 {R : Type*} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  let a := g 0 0
  let b := g 0 1
  let c := g 1 0
  let d := g 1 1
  !![a ^ 3, a ^ 2 * b, a * b ^ 2, b ^ 3;
     3 * a ^ 2 * c, a ^ 2 * d + 2 * a * b * c, 2 * a * b * d + b ^ 2 * c, 3 * b ^ 2 * d;
     3 * a * c ^ 2, 2 * a * c * d + b * c ^ 2, a * d ^ 2 + 2 * b * c * d, 3 * b * d ^ 2;
     c ^ 3, c ^ 2 * d, c * d ^ 2, d ^ 3]

/-- The image of `h = diag(1, -1)` on binary cubics. -/
def H0 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![3, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -3]

/-- The image of the raising operator `e = E₀₁` (`x ∂/∂y`) on binary cubics. -/
def X0 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![0, 1, 0, 0; 0, 0, 2, 0; 0, 0, 0, 3; 0, 0, 0, 0]

/-- The image of the lowering operator `f = E₁₀` (`y ∂/∂x`) on binary cubics. -/
def Y0 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 0, 0; 3, 0, 0, 0; 0, 2, 0, 0; 0, 0, 1, 0]

/-- The standard principal `𝔰𝔩₂`: the span of `H0`, `X0`, `Y0` in `4 × 4` matrices. -/
def principalSl2 (K : Type*) [Field K] : Submodule K (Matrix (Fin 4) (Fin 4) K) :=
  Submodule.span K {H0 K, X0 K, Y0 K}

/-- Conjugation by `B` maps the standard principal `𝔰𝔩₂` into itself. -/
def NormalizesStd {K : Type*} [Field K] (B : GL (Fin 4) K) : Prop :=
  ∀ x ∈ principalSl2 K,
    (B : Matrix (Fin 4) (Fin 4) K) * x * ((B⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) ∈
      principalSl2 K

/-- `G` normalizes a principal `𝔰𝔩₂`: over an algebraic closure of `K`, in some basis, every
element of `G` normalizes the standard principal `𝔰𝔩₂` (Section 4 of the paper). -/
def NormalizesPrincipalSl2 {K : Type*} [Field K] (G : Subgroup (GL (Fin 4) K)) : Prop :=
  ∃ P : GL (Fin 4) (AlgebraicClosure K), ∀ g ∈ G,
    NormalizesStd (P⁻¹ * GeneralLinearGroup.map (algebraMap K (AlgebraicClosure K)) g * P)

/-- The five alternatives (i)-(v) of the paper's Lemma 2.7, with `M = 3840`: (i) `G` stabilizes a
proper nonzero subspace; (ii) a subgroup of index at most `2` does; (iii) a subgroup of index at most
`4` commutes with a non-scalar endomorphism; (iv) `G` normalizes a principal `𝔰𝔩₂`; (v) a subgroup
of index at most `3840` acts by scalars (equivalently the image of `G` in `PGL₄` has order at most
`3840`). -/
def LemmaTwoSevenAlternatives {K : Type*} [Field K] (G : Subgroup (GL (Fin 4) K)) : Prop :=
  StabilizesProperSubspace G ∨
  (∃ H ≤ G, H.relIndex G ≠ 0 ∧ H.relIndex G ≤ 2 ∧ StabilizesProperSubspace H) ∨
  (∃ H ≤ G, H.relIndex G ≠ 0 ∧ H.relIndex G ≤ 4 ∧ HasNonscalarCommutant H) ∨
  NormalizesPrincipalSl2 G ∨
  (∃ N ≤ G, N.relIndex G ≠ 0 ∧ N.relIndex G ≤ 3840 ∧
    ∀ n ∈ N, IsScalar (n : Matrix (Fin 4) (Fin 4) K))

end SerreUniformity
