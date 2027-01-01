import EPIPaperIActualPlaneChartZeroLocalizationRescale

/-! The two-sided ring equivalence in the original X₀ chart. No scheme
arrow or line-bundle comparison is part of this module. -/
open HomogeneousLocalization

namespace EPIPaperI.ActualPlaneChartZero.Equivalence

open EPIPaperI.ActualPlaneChartZero.Reverse
open EPIPaperI.ActualPlaneChartZero.Fractions
open EPIPaperI.ActualPlaneChartZero.FractionNormalization
open EPIPaperI.ActualPlaneChartZero.LocalizationRescale

noncomputable section
universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The reverse substitution recovers the original homogeneous fraction.
Cancellation is by a unit in the actual localization, not a domain
hypothesis on an auxiliary ring. -/
theorem toChart_coordinateEvaluation_fraction (d : ℕ)
    (F : Poly₃ K) (hF : F ∈ grade K d) :
    toChart K (coordinateEvaluation K F) = homogeneousFraction K d F hF := by
  apply HomogeneousLocalization.val_injective
  let q : locRing K := algebraMap (Poly₃ K) (locRing K) (x₀ K)
  have hq : IsUnit q :=
    IsLocalization.Away.algebraMap_isUnit (S := locRing K) (x₀ K)
  have hScaled : (toChart K (coordinateEvaluation K F)).val * q ^ d =
      algebraMap (Poly₃ K) (locRing K) F :=
    (mul_comm _ _).trans (original_homogeneous_image_rescale K d F hF).symm
  have hFraction : (homogeneousFraction K d F hF).val * q ^ d =
      algebraMap (Poly₃ K) (locRing K) F :=
    homogeneousFraction_clear_X₀ K d F hF
  exact (hq.pow d).mul_right_cancel (hScaled.trans hFraction.symm)

/-- The other identity, now on every element of the actual zero-degree chart. -/
theorem toChart_comp_dehomogenize :
    (toChart K).comp (dehomogenize K) = RingHom.id (chartRing K) := by
  apply RingHom.ext
  intro z
  obtain ⟨d, F, hF, rfl⟩ := every_chart_element_is_homogeneousFraction K z
  change toChart K (dehomogenize K (homogeneousFraction K d F hF)) =
    homogeneousFraction K d F hF
  exact (congrArg (fun f : Poly₂ K => toChart K f)
    (dehomogenize_homogeneousFraction K d F hF)).trans
      (toChart_coordinateEvaluation_fraction K d F hF)

/-- The certified algebraic coordinate comparison, with the original maps
as the forward and inverse functions. -/
def chartRingEquiv : chartRing K ≃+* Poly₂ K where
  toFun := dehomogenize K
  invFun := toChart K
  left_inv := DFunLike.congr_fun (toChart_comp_dehomogenize K)
  right_inv := DFunLike.congr_fun (dehomogenize_comp_toChart K)
  map_mul' := map_mul (dehomogenize K)
  map_add' := map_add (dehomogenize K)

theorem chartRingEquiv_coordinateRatio (i : Fin 2) :
    chartRingEquiv K (coordinateRatio K i) = MvPolynomial.X i :=
  dehomogenize_coordinateRatio K i

theorem chartRingEquiv_symm_X (i : Fin 2) :
    (chartRingEquiv K).symm (MvPolynomial.X i) = coordinateRatio K i :=
  toChart_X K i

end
end EPIPaperI.ActualPlaneChartZero.Equivalence
