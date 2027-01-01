import EPIPaperISexticOriginalCobleConductorPuncture
import EPIPaperISexticOriginalDenseOpenBirational
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! The exact existing localized normalization, now at the original conductor
element, is the common puncture of the original A chart and the actual Q°.
Its original localization arrow to Spec SrcA is schematically dominant. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory TopologicalSpace BiranII
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable (t : actualReesIndex (OriginalCobleOldCoordinateCenter K))

abbrev originalCobleConductorIndexOnCurve := originalCobleAffinePlaneQuotient K t.val

private theorem conductorIndex_mem :
    originalCobleConductorIndexOnCurve K t ∈ originalCobleAffineConductor K := by
  change t.val ∈ (originalCobleAffineConductor K).comap (originalCobleAffinePlaneQuotient K)
  rw [originalCobleAffineConductor_comap K]
  exact t.property.1

theorem originalCobleConductorLocalizedToQ_isOpenImmersion :
    IsOpenImmersion (literalOriginalADenseOpenToQuotient K (originalCobleConductorIndexOnCurve K t)) :=
  literalOriginalADenseOpenToQuotient_isOpenImmersion K _
    (originalCobleNormalization_awayMap_bijective_at_conductor K _ (conductorIndex_mem K t))

attribute [local instance] originalCobleConductorLocalizedToQ_isOpenImmersion

theorem originalCobleConductorLocalizedToQ_range
    (hp : let F := (actualImageFactorRing K).comp (originalCobleAffinePlaneQuotient K)
      (OriginalCobleOldCoordinateCenter K).map F = Ideal.span {F t.val}) :
    (literalOriginalADenseOpenToQuotient K (originalCobleConductorIndexOnCurve K t)).opensRange =
      (literalSexticQuotientY0Open K) ⊓ originalCobleCurvePuncturedOpen K := by
  let d := originalCobleConductorIndexOnCurve K t
  let A := AffineImageRing K
  let j := originalY0SpecInclusion K
  let v := literalOriginalADenseImageChart K d
  let δ := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away d)))
  let f := Localization.awayMap (actualImageFactorRing K) d
  let e := Scheme.Spec.mapIso (RingEquiv.ofBijective f
    (originalCobleNormalization_awayMap_bijective_at_conductor K d (conductorIndex_mem K t))).toCommRingCatIso.op
  let _ : IsOpenImmersion v := literalOriginalADenseImageChart_isOpenImmersion K d
    (originalCobleNormalization_awayMap_bijective_at_conductor K d (conductorIndex_mem K t))
  let _ : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (originalY0SpecInclusion K))
  let _ : IsOpenImmersion δ :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of A) d
  have hv : v.opensRange = PrimeSpectrum.basicOpen d := by
    change (e.hom ≫ δ).opensRange = PrimeSpectrum.basicOpen d
    exact (Scheme.Hom.opensRange_comp_of_isIso e.hom δ).trans
      (Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of A) d)
  have hj : j.opensRange = literalSexticQuotientY0Open K := by
    let U := literalSexticQuotientY0Open K
    change ((literalSexticQuotientY0ChartIso K).inv ≫ U.ι).opensRange = U
    exact (Scheme.Hom.opensRange_comp_of_isIso _ U.ι).trans U.opensRange_ι
  have hd : v.opensRange = j ⁻¹ᵁ originalCobleCurvePuncturedOpen K :=
    hv.trans (originalCobleConductorPuncture_preimage K t hp).symm
  change (v ≫ j).opensRange = _
  exact (Scheme.Hom.opensRange_comp v j).trans
    ((congrArg (fun W => j ''ᵁ W) hd).trans
      ((j.image_preimage_eq_opensRange_inf (originalCobleCurvePuncturedOpen K)).trans
        (congrArg (fun W => W ⊓ originalCobleCurvePuncturedOpen K) hj)))

theorem originalCobleConductorLocalizedToSource_kernel
    (hn : (actualImageFactorRing K) (originalCobleConductorIndexOnCurve K t) ≠ 0) :
    (literalOriginalADenseSourceChart K (originalCobleConductorIndexOnCurve K t)).ker = ⊥ := by
  let d := originalCobleConductorIndexOnCurve K t
  let r := literalOriginalADenseSourceChart K d
  let B := CommRingCat.of (SrcA K)
  let _ : IsDomain (Localization.Away (Polynomial.X : Polynomial K)) :=
    Localization.Away.isDomain Polynomial.X_ne_zero
  let _ : IsDomain (SrcA K) := Function.Injective.isDomain
    (AChart_gm K).toRingHom (AChart_gm K).injective
  let p : Spec B := genericPoint (Spec B)
  let pRing : PrimeSpectrum (SrcA K) := p
  have hbot : pRing.asIdeal = (⊥ : Ideal (SrcA K)) :=
    congrArg (fun x : PrimeSpectrum (SrcA K) => x.asIdeal) (genericPoint_eq_bot_of_affine B)
  have hpB : pRing ∈ PrimeSpectrum.basicOpen (actualImageFactorRing K d) :=
    (PrimeSpectrum.mem_basicOpen (actualImageFactorRing K d) pRing).mpr fun h =>
      hn (Ideal.mem_bot.mp ((congrArg (fun I : Ideal (SrcA K) =>
        actualImageFactorRing K d ∈ I) hbot).mp h))
  let _ : IsOpenImmersion r := literalOriginalADenseSourceChart_isOpenImmersion K d
  have hr : p ∈ r.opensRange := (literalOriginalADenseSourceChart_opensRange K d).symm ▸ hpB
  let _ : IsDominant r := by
    constructor
    rw [DenseRange,dense_iff_closure_eq]
    have hj : ({p} : Set (Spec B)) ⊆ Set.range r :=
      Set.singleton_subset_iff.mpr (Scheme.Hom.mem_opensRange.mp hr)
    have hh := closure_mono hj
    rw [isGenericPoint_def.mp (genericPoint_spec (Spec B))] at hh
    exact Set.Subset.antisymm (Set.subset_univ _) hh
  let _ : IsSchemeTheoreticallyDominant r := IsSchemeTheoreticallyDominant.of_isDominant r
  exact r.ker_eq_bot

end EPIPaperISexticProj.E0AlgebraicSpecialization
