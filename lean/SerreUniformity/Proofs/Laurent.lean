-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SerreUniformity.Proofs.Image
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.NormNum

/-!
# The obstruction over a Laurent series field

Here F is the fraction field of the power series ring and L can be any
Galois extension of F carrying a solution basis. In particular it can be
a separable closure. Scalar descent is an application of Galois theory.
-/

@[expose] public section

namespace SerreUniformity
open Matrix

namespace Cubic
open PowerSeries

private lemma laurent_pole {k F : Type*} [Field k] [Field F]
    [Algebra (PowerSeries k) F] [IsFractionRing (PowerSeries k) F] (x : F) :
    ∃ n : ℕ, ∃ r : PowerSeries k,
      (algebraMap (PowerSeries k) F) X ^ n * x = (algebraMap (PowerSeries k) F) r := by
  let f := algebraMap (PowerSeries k) F
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (PowerSeries k) x
  obtain ⟨w, hw⟩ := isUnit_divided_by_X_pow_order (nonZeroDivisors.ne_zero hb)
  have hb' : X ^ b.order.toNat * (w : PowerSeries k) = b := by
    rw [hw, X_pow_order_mul_divXPowOrder]
  refine ⟨b.order.toNat, a * (↑(w⁻¹) : PowerSeries k), ?_⟩
  rw [← mul_div_assoc, div_eq_iff (map_ne_zero_of_mem_nonZeroDivisors f
    (IsFractionRing.injective (PowerSeries k) F) hb), ← map_mul, ← map_pow, ← map_mul]
  congr 1
  conv_rhs => arg 2; rw [← hb']
  rw [mul_comm (X ^ _), mul_comm (X ^ _), ← mul_assoc, mul_assoc a _ (w : PowerSeries k),
    Units.inv_mul, mul_one]

lemma galois_pole {k F L : Type*} [Field k] [Field F] [Field L]
    [Algebra (PowerSeries k) F] [IsFractionRing (PowerSeries k) F]
    [Algebra F L] [IsGalois F L] (x : L) (hx : ∀ g : L ≃ₐ[F] L, g x = x) :
    let ι := (algebraMap F L).comp (algebraMap (PowerSeries k) F)
    ∃ n : ℕ, ∃ r : PowerSeries k, ι X ^ n * x = ι r := by
  obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hx
  obtain ⟨n, r, hr⟩ := laurent_pole (k := k) y
  exact ⟨n, r, by rw [RingHom.comp_apply, RingHom.comp_apply, ← map_pow, ← map_mul, hr]⟩

lemma nonzero120 (p : ℕ) [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    (hp : 7 < p) : (120 : k) ≠ 0 := by
  intro hz
  have hd := (CharP.cast_eq_zero_iff k p 120).mp (by simpa using hz)
  have hprime : p.Prime := Fact.out
  rw [show 120 = 5 * (3 * (2 * (2 * 2))) by decide, hprime.dvd_mul, hprime.dvd_mul,
    hprime.dvd_mul, hprime.dvd_mul] at hd
  rcases hd with h | h | h | h | h <;> have := Nat.le_of_dvd (by decide) h <;> omega

end Cubic

theorem thm_4_1_laurent_proof (p e : ℕ) [Fact p.Prime] (he : 0 < e) (hp : max 7 (2 * e + 1) < p)
    {k F L : Type*} [Field k] [Field F] [Field L] [Algebra (PowerSeries k) F]
    [IsFractionRing (PowerSeries k) F] [Algebra F L] [IsGalois F L]
    (κ : AlgebraicClosure (ZMod p) →+* k) (B : Cubic.Mat (PowerSeries k))
    (hB : ∃ U V : (Cubic.Mat (PowerSeries k))ˣ,
      B = (U : Cubic.Mat (PowerSeries k)) * diagonal ![(PowerSeries.X : PowerSeries k) ^ e, PowerSeries.X ^ e, 1, 1] * ↑V)
    (A : GL (Fin 4) L) (ρ : (L ≃ₐ[F] L) →* GL (Fin 4) (ZMod p))
    (hF : (A : Cubic.Mat L).map (fun x => x ^ p) =
      B.map ((algebraMap F L).comp (algebraMap (PowerSeries k) F)) * (A : Cubic.Mat L))
    (hG : ∀ g : L ≃ₐ[F] L, (A : Cubic.Mat L).map g = (A : Cubic.Mat L) *
      (ρ g : Cubic.Mat (ZMod p)).map (fun x => (x.val : L))) :
    ¬ NormalizesPrincipalSl2 ρ.range := by
  let ι := (algebraMap F L).comp (algebraMap (PowerSeries k) F)
  let c := PowerSeries.C.comp κ
  have hi : Function.Injective ι :=
    (algebraMap F L).injective.comp (IsFractionRing.injective (PowerSeries k) F)
  have : CharP k p := charP_of_injective_ringHom κ.injective p
  have : CharP L p := charP_of_injective_ringHom
    (show Function.Injective (ι.comp (PowerSeries.C : k →+* PowerSeries k)) from
      hi.comp PowerSeries.C_injective) p
  let σ := fun g : L ≃ₐ[F] L => g.toRingEquiv.toRingHom
  obtain ⟨U, V, h⟩ := hB
  let t := (PowerSeries.X : PowerSeries k) ^ e
  let D := (↑(V⁻¹) : Cubic.Mat (PowerSeries k)) * diagonal ![1, 1, t, t] * ↑(U⁻¹)
  have hs : Cubic.SmithPair t D B := ⟨V⁻¹, U⁻¹, rfl, by simpa only [inv_inv] using h⟩
  apply thm_4_1_image_proof p e he (max_lt_iff.mp hp).2 ι PowerSeries.constantCoeff hi
    (Cubic.nonzero120 p (max_lt_iff.mp hp).1) PowerSeries.X PowerSeries.X_ne_zero
    (fun _ => PowerSeries.X_dvd_iff.symm) c σ
    (fun g x => g.commutes _) (fun x hx => Cubic.galois_pole (k := k) (F := F) x hx)
    D B hs A ρ hF
  intro g
  refine (hG g).trans ?_
  congr 1
  let f := (ι.comp c).comp (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))
  ext i j
  change (((ρ g : Cubic.Mat (ZMod p)) i j).val : L) = f _
  exact (map_natCast f _).symm.trans (congrArg f (ZMod.natCast_zmod_val _))

end SerreUniformity
