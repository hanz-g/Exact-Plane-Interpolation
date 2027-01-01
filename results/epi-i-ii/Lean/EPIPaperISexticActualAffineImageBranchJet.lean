import EPIPaperISexticActualSameLiftAffineImage
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic.NormNum

/-! Unit-speed dual-number arrows into the actual affine image of the original sextic. The
parameter is the literal normalization coordinate X/Z. -/
noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type*) [Field K]

private def affineJetParameter (a : K) : TrivSqZeroExt K K := (a,1)

private theorem affineJetParameter_unit (a : K) (u : IsUnit a) :
    IsUnit (affineJetParameter K a) :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr u

/-- Perturb [a:1] to [a+ε:1] on the actual normalization A chart,
then restrict along the existing actual affine image inclusion. -/
def actualAffineImageParamJet (a : K) (u : IsUnit a) :
    AffineImageRing K →+* TrivSqZeroExt K K :=
  (paramAtA (algebraMap K (TrivSqZeroExt K K)) (affineJetParameter_unit K a u)).comp
    (actualImageFactorRing K)

private theorem affineJetParamPolynomial_reduce (a : K) :
    (TrivSqZeroExt.fstHom K K K).toRingHom.comp
      (paramPolynomial (algebraMap K (TrivSqZeroExt K K)) (affineJetParameter K a)) =
      paramPolynomial (RingHom.id K) a := by
  let e : K →+* TrivSqZeroExt K K := algebraMap K (TrivSqZeroExt K K)
  let π := (TrivSqZeroExt.fstHom K K K).toRingHom
  apply MvPolynomial.ringHom_ext
  · intro c
    change π (MvPolynomial.eval₂Hom e (paramCoords (affineJetParameter K a))
      (MvPolynomial.C c)) =
      MvPolynomial.eval₂Hom (RingHom.id K) (paramCoords a) (MvPolynomial.C c)
    rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
    exact (TrivSqZeroExt.fstHom K K K).commutes c
  · intro j
    change π (MvPolynomial.eval₂Hom e (paramCoords (affineJetParameter K a))
      (MvPolynomial.X j)) =
      MvPolynomial.eval₂Hom (RingHom.id K) (paramCoords a) (MvPolynomial.X j)
    rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
    by_cases h : j = 0
    · simpa only [paramCoords, ite_eq_left h] using
        (show π (affineJetParameter K a) = a from rfl)
    · simpa only [paramCoords, ite_eq_right h] using (map_one π)

private theorem affineJetAway_congr {φ ψ : Poly K →+* K}
    (h : φ = ψ) (hφ : IsUnit (φ (formA K))) (hψ : IsUnit (ψ (formA K))) :
    Away.lift (grade K) φ hφ = Away.lift (grade K) ψ hψ := by
  subst ψ
  rfl

/-- The closed point of this actual dual-number arrow is the already
verified affine-image evaluation, as an equality of ring homomorphisms. -/
theorem actualAffineImageParamJet_reduce (a : K) (u : IsUnit a) :
    (TrivSqZeroExt.fstHom K K K).toRingHom.comp (actualAffineImageParamJet K a u) =
      actualAffineImageParamRead K a u := by
  let π := (TrivSqZeroExt.fstHom K K K).toRingHom
  let e : K →+* TrivSqZeroExt K K := algebraMap K (TrivSqZeroExt K K)
  have h : π.comp (paramAtA e (affineJetParameter_unit K a u)) =
      paramAtA (RingHom.id K) u := by
    exact (RingHom.comp_homogeneousLocalizationAwayLift π
      (paramPolynomial e (affineJetParameter K a))
      (unitA e (affineJetParameter_unit K a u))).trans
      (affineJetAway_congr K (affineJetParamPolynomial_reduce K a) _
        (unitA (RingHom.id K) u))
  exact (RingHom.comp_assoc _ _ _).symm.trans
    (congrArg (fun q : SrcA K →+* K => q.comp (actualImageFactorRing K)) h)

/-- The very same reduction, contravariantly on affine schemes. -/
theorem actualAffineImageParamJet_Spec_reduce (a : K) (u : IsUnit a) :
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (actualAffineImageParamJet K a u)) =
      Spec.map (CommRingCat.ofHom (actualAffineImageParamRead K a u)) := by
  exact (Spec.map_comp (CommRingCat.ofHom (actualAffineImageParamJet K a u))
    (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom)).symm.trans
    (congrArg (fun q : AffineImageRing K →+* K => Spec.map (CommRingCat.ofHom q))
      (actualAffineImageParamJet_reduce K a u))

/-- The two literal quotient-coordinate classes U=B/A and V=C/A. -/
def actualAffineImageJetCoord (j : Fin 2) : AffineImageRing K :=
  Ideal.Quotient.mk (affineImageIdeal K) (MvPolynomial.X j)

private theorem actualAffineImageJetCoord_B :
    actualImageFactorRing K (actualAffineImageJetCoord K 0) = ratioBA K := by
  change actualImageFactorRing K
    (Ideal.Quotient.mk (affineImageIdeal K) (MvPolynomial.X (0 : Fin 2))) = ratioBA K
  rw [show actualImageFactorRing K
      (Ideal.Quotient.mk (affineImageIdeal K) (MvPolynomial.X (0 : Fin 2))) =
        affinePlaneMap K (MvPolynomial.X (0 : Fin 2)) from
    RingHom.congr_fun (actualImageFactorRing_comp K) (MvPolynomial.X (0 : Fin 2))]
  change chartPullback K ((planeWrite K) (MvPolynomial.X (0 : Fin 2))) = ratioBA K
  rw [planeWrite, MvPolynomial.aeval_X]
  exact chartPullback_Y1 K

private theorem actualAffineImageJetCoord_C :
    actualImageFactorRing K (actualAffineImageJetCoord K 1) = ratioCA K := by
  change actualImageFactorRing K
    (Ideal.Quotient.mk (affineImageIdeal K) (MvPolynomial.X (1 : Fin 2))) = ratioCA K
  rw [show actualImageFactorRing K
      (Ideal.Quotient.mk (affineImageIdeal K) (MvPolynomial.X (1 : Fin 2))) =
        affinePlaneMap K (MvPolynomial.X (1 : Fin 2)) from
    RingHom.congr_fun (actualImageFactorRing_comp K) (MvPolynomial.X (1 : Fin 2))]
  change chartPullback K ((planeWrite K) (MvPolynomial.X (1 : Fin 2))) = ratioCA K
  rw [planeWrite, MvPolynomial.aeval_X]
  exact chartPullback_Y2 K

private def affineJetInv (a : K) : TrivSqZeroExt K K := (a⁻¹,-(a⁻¹)^2)

private theorem affineJetParameter_mul_inv (a : K) (u : IsUnit a) :
    affineJetParameter K a * affineJetInv K a = 1 := by
  apply TrivSqZeroExt.ext
  · change a * a⁻¹ = 1
    exact mul_inv_cancel₀ u.ne_zero
  · change a * (-(a⁻¹)^2) + 1 * a⁻¹ = 0
    calc
      _ = a⁻¹ - (a*a⁻¹)*a⁻¹ := by ring
      _ = 0 := by rw [mul_inv_cancel₀ u.ne_zero, one_mul, sub_self]

private theorem affineJetRatio_B (a : K) (u : IsUnit a) :
    actualAffineImageParamJet K a u (actualAffineImageJetCoord K 0) =
      (affineJetParameter K a)^4 + affineJetInv K a := by
  change paramAtA (algebraMap K (TrivSqZeroExt K K)) (affineJetParameter_unit K a u)
    (actualImageFactorRing K (actualAffineImageJetCoord K 0)) = _
  rw [actualAffineImageJetCoord_B K]
  exact read_actual_BA _ (affineJetParameter_mul_inv K a u) (affineJetParameter_unit K a u)

private theorem affineJetRatio_C (a : K) (u : IsUnit a) :
    actualAffineImageParamJet K a u (actualAffineImageJetCoord K 1) =
      89*(affineJetParameter K a)^3 + (affineJetInv K a)^2 := by
  change paramAtA (algebraMap K (TrivSqZeroExt K K)) (affineJetParameter_unit K a u)
    (actualImageFactorRing K (actualAffineImageJetCoord K 1)) = _
  rw [actualAffineImageJetCoord_C K]
  exact read_actual_CA _ (affineJetParameter_mul_inv K a u) (affineJetParameter_unit K a u)

/-- First-order coefficient on the j-th literal plane coordinate class. -/
def actualAffineImageJetCoefficient (a : K) (u : IsUnit a) (j : Fin 2) : K :=
  (actualAffineImageParamJet K a u (actualAffineImageJetCoord K j)).snd

private theorem affineJet_snd_mul (x y : TrivSqZeroExt K K) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst := rfl

/-- Unit-speed first coefficient of the actual Laurent function B/A. -/
theorem actualAffineImageJetCoefficient_B (a : K) (u : IsUnit a) :
    actualAffineImageJetCoefficient K a u 0 = 4*a^3 - (a⁻¹)^2 := by
  unfold actualAffineImageJetCoefficient
  rw [affineJetRatio_B K a u, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_pow]
  norm_num [affineJetParameter, affineJetInv, smul_eq_mul, nsmul_eq_mul]; ring

/-- Unit-speed first coefficient of the actual Laurent function C/A. -/
theorem actualAffineImageJetCoefficient_C (a : K) (u : IsUnit a) :
    actualAffineImageJetCoefficient K a u 1 = 267*a^2 - 2*(a⁻¹)^3 := by
  unfold actualAffineImageJetCoefficient
  rw [affineJetRatio_C K a u, TrivSqZeroExt.snd_add, affineJet_snd_mul K,
    TrivSqZeroExt.snd_pow, TrivSqZeroExt.fst_pow, TrivSqZeroExt.snd_pow]
  have h89 : (89 : TrivSqZeroExt K K) = ((89 : K),0) := rfl
  rw [h89]
  norm_num [affineJetParameter, affineJetInv, smul_eq_mul, nsmul_eq_mul]; ring

end EPIPaperISexticProj
