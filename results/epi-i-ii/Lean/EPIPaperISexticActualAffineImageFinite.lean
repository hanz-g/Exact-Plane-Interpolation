import EPIPaperISexticAffineImageSpec
import EPIPaperISexticActualAChartFiniteCore

/-! Finiteness of the source chart over its affine image follows by transport along the
coordinate isomorphism. -/
noncomputable section

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

def actualAffineTargetToImage : Tgt0 K →+* AffineImageRing K :=
  (Ideal.Quotient.mk (affineImageIdeal K)).comp (planeAffineIso K).symm.toAlgHom.toRingHom

theorem actualAffineTargetToImage_surjective : Function.Surjective
    (actualAffineTargetToImage K) :=
  Ideal.Quotient.mk_surjective.comp (planeAffineIso K).symm.surjective

theorem actualImageFactorRing_comp_target :
    (actualImageFactorRing K).comp (actualAffineTargetToImage K) = chartPullback K := by
  apply RingHom.ext
  intro x
  let p : AffPlane K := (planeAffineIso K).symm x
  have hp : planeWrite K p = x := (planeAffineIso K).apply_symm_apply x
  have h := RingHom.congr_fun (actualImageFactorRing_comp K) p
  change actualImageFactorRing K (Ideal.Quotient.mk (affineImageIdeal K) p) =
    chartPullback K (planeWrite K p) at h
  change actualImageFactorRing K (Ideal.Quotient.mk (affineImageIdeal K) p) =
    chartPullback K x
  exact h.trans (congrArg (chartPullback K) hp)

theorem actualImageFactorRing_finite : (actualImageFactorRing K).Finite := by
  apply RingHom.Finite.of_comp_finite (f := actualAffineTargetToImage K)
  rw [actualImageFactorRing_comp_target]
  exact actual_A_chart_ring_finite K

end EPIPaperISexticProj
