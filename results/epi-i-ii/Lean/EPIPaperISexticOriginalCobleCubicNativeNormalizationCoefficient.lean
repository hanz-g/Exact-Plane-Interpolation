import EPIPaperISexticOriginalCobleCubicOldPlaneFrameRead
import EPIPaperISexticOriginalCobleAChartOverPlane
import EPIPaperISexticOriginalCobleConductorReesChart

/-! Literal coefficient of a cubic on the actual original normalization
of the old A-chart, first with the two genuine plane-to-A ring maps and
then in the actual homogeneous-denominator localization. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj HomogeneousLocalization BiranII
open EPIPaperI.ActualPlaneChartZero (Poly₂ dehomogenize)
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
theorem originalCobleCubicAffineNormalizationCoefficient (p : planeGrade K 3) :
    originalCobleAffineNormalizationFromPlane K (originalCobleCubicOnOldAffinePlane K p) =
      chartPullback K (originalCobleCubicPlaneNumerator K p) := by
  let n := originalCobleCubicPlaneNumerator K p
  let f := actualImageFactorRing K
  have h₀ := RingHom.congr_fun (originalCobleAffinePlaneQuotient_degreeZero K) n
  have h₁ := RingHom.congr_fun (literalY0AffineImageToNamedChart_factor K) n
  exact (congrArg f h₀).symm.trans h₁

omit [CharZero K] [IsAlgClosed K] in
theorem originalCobleCubicAffineNormalization_clear (p : planeGrade K 3) :
    algebraMap (SrcA K) (OrdA K)
        (originalCobleAffineNormalizationFromPlane K (originalCobleCubicOnOldAffinePlane K p)) *
      (algebraMap (Poly K) (OrdA K) (formA K))^3 =
      algebraMap (Poly K) (OrdA K) (literalSexticSubstitution K p.val) := by
  rw [originalCobleCubicAffineNormalizationCoefficient K p]
  exact chartPullback_Y0_clear_numerator K 3 p.val
    (by simpa only [Nat.nsmul_eq_mul,mul_one] using p.property)

theorem originalCobleCubicConductorChart_normalization_read
    (p : planeGrade K 3) (t : actualReesIndex (OriginalCobleOldCoordinateCenter K))
    (hn : originalCobleAffineNormalizationFromPlane K t.val ≠ 0)
    (hp : (OriginalCobleOldCoordinateCenter K).map (originalCobleAffineNormalizationFromPlane K) =
      Ideal.span (Set.singleton (originalCobleAffineNormalizationFromPlane K t.val))) :
    let B := actualReesChart (OriginalCobleOldCoordinateCenter K) t
    originalCobleConductorReesChartRingHom K t hn hp
        (algebraMap (Poly₂ K) B (originalCobleCubicOnOldAffinePlane K p)) =
      chartPullback K (originalCobleCubicPlaneNumerator K p) := by
  exact (RingHom.congr_fun (originalCobleConductorReesChartRingHom_coeff K t hn hp)
    (originalCobleCubicOnOldAffinePlane K p)).trans
    (originalCobleCubicAffineNormalizationCoefficient K p)

end EPIPaperISexticProj.E0AlgebraicSpecialization
