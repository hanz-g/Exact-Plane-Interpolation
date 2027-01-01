import EPIPaperISexticOriginalCobleActualStrictTransformToCurve
import EPIPaperISexticOriginalCoblePuncturedIdealScalars

/-! The actual punctured sextic is the literal open of the original curve
obtained by removing its marked points in the plane. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open EPIPaperI.ActualPlaneChartZero.NativeScheme (originalPlane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev originalCobleCurvePuncturedOpen : (LiteralSexticQuotientProj K).Opens :=
  (literalSexticOriginalQuotientToPlane K) ⁻¹ᵁ originalCobleMarkedPlaneComplement K

theorem originalCoblePuncturedSexticToCurve_isOpenImmersion :
    IsOpenImmersion (originalCoblePuncturedSexticToCurve K) := by
  let r := originalCobleOldPuncturedToPlane K
  let _ : IsOpenImmersion r := originalCobleOldPuncturedToPlane_isOpenImmersion K
  exact (inferInstance : IsOpenImmersion (pullback.snd r (literalSexticOriginalQuotientToPlane K)))

attribute [local instance] originalCoblePuncturedSexticToCurve_isOpenImmersion

theorem originalCoblePuncturedSexticToCurve_opensRange :
    (originalCoblePuncturedSexticToCurve K).opensRange = originalCobleCurvePuncturedOpen K := by
  let q := literalSexticOriginalQuotientToPlane K
  let r := originalCobleOldPuncturedToPlane K
  let U := originalCobleMarkedPlaneComplement K
  let π := originalCobleGluedOldProjection K
  let e := originalCobleGluedOldComplementIso K
  let _ : IsOpenImmersion r := originalCobleOldPuncturedToPlane_isOpenImmersion K
  have he : e.hom ≫ U.ι = r :=
    (congrArg (fun f => f ≫ U.ι) (originalCobleGluedOldComplementIso_hom K)).trans
      (morphismRestrict_ι π U)
  have hr : r.opensRange = (e.hom ≫ U.ι).opensRange := by
    apply Opens.ext
    change Set.range r = Set.range (e.hom ≫ U.ι)
    rw [he]
  have hU : r.opensRange = U :=
    hr.trans ((Scheme.Hom.opensRange_comp_of_isIso e.hom U.ι).trans U.opensRange_ι)
  exact (Scheme.Hom.opensRange_pullbackSnd r q).trans
    (congrArg (fun W : (originalPlane K).Opens => q ⁻¹ᵁ W) hU)

private theorem originalCoblePuncturedSexticToCurve_range :
    Set.range (originalCoblePuncturedSexticToCurve K) =
      Set.range (originalCobleCurvePuncturedOpen K).ι := by
  have h := (originalCoblePuncturedSexticToCurve_opensRange K).trans
    (originalCobleCurvePuncturedOpen K).opensRange_ι.symm
  exact congrArg (fun W : (LiteralSexticQuotientProj K).Opens =>
    (W : Set (LiteralSexticQuotientProj K))) h

def originalCoblePuncturedSexticIsoCurveOpen :
    OriginalCoblePuncturedSextic K ≅ (originalCobleCurvePuncturedOpen K).toScheme :=
  IsOpenImmersion.isoOfRangeEq (originalCoblePuncturedSexticToCurve K)
    (originalCobleCurvePuncturedOpen K).ι (originalCoblePuncturedSexticToCurve_range K)

theorem originalCoblePuncturedSexticIsoCurveOpen_over_curve :
    (originalCoblePuncturedSexticIsoCurveOpen K).hom ≫ (originalCobleCurvePuncturedOpen K).ι =
      originalCoblePuncturedSexticToCurve K :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ (originalCoblePuncturedSexticToCurve_range K)

end EPIPaperISexticProj.E0AlgebraicSpecialization
