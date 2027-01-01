import EPIPaperISexticOriginalCobleOriginalGammaAExceptionalIdeal
import EPIPaperISexticOriginalCobleOriginalGammaTwentyFactorReesIndex

/-! The actual kernel-lift into Γ arising from the native conductor chart
has no residual deck ambiguity: it is the literal normalization A inclusion.
The comparison uses the common original puncture and separatedness over Q. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private theorem originalCobleGammaConormalAChart_over_curve :
    originalCobleGammaConormalAChart K ≫ originalCobleActualStrictTransformToCurve K =
      Spec.map (CommRingCat.ofHom (actualImageFactorRing K)) ≫ originalY0SpecInclusion K := by
  let e := originalCobleStrictTransformIsoSource K
  let a := literalSourceChartInclusion K 0
  let F := literalSexticOriginalToQuotient K
  let h := originalCobleActualStrictTransformToCurve K
  have he : e.hom ≫ F = h := originalCobleStrictTransformIsoSource_over_curve K
  have hi : e.inv ≫ h = F :=
    (congrArg (fun z => e.inv ≫ z) he.symm).trans (e.inv_hom_id_assoc F)
  change (a ≫ e.inv) ≫ h = _
  exact (Category.assoc a e.inv h).trans ((congrArg (fun z => a ≫ z) hi).trans
    ((literalSexticOriginalToQuotient_chart K 0).trans (literalOriginalQ_A_chartArrow K)))

theorem originalCobleConductorNormalizationToStrictTransform_eq_canonicalA
    (t : actualReesIndex (OriginalCobleOldCoordinateCenter K))
    (hn : originalCobleAffineNormalizationFromPlane K t.val ≠ 0)
    (hp : (OriginalCobleOldCoordinateCenter K).map (originalCobleAffineNormalizationFromPlane K) =
      Ideal.span (Set.singleton (originalCobleAffineNormalizationFromPlane K t.val))) :
    originalCobleConductorNormalizationToStrictTransform K t hn hp =
      originalCobleGammaConormalAChart K := by
  let B := Spec (CommRingCat.of (SrcA K))
  let Q := LiteralSexticQuotientProj K
  let G := OriginalCobleActualStrictTransform K
  let h : G ⟶ Q := originalCobleActualStrictTransformToCurve K
  let t0 := originalCobleConductorIndexOnCurve K t
  let O := OriginalCobleConductorOverlapScheme K t
  let r : O ⟶ B := literalOriginalADenseSourceChart K t0
  let b : O ⟶ Q := originalCobleConductorOverlapToQ K t
  let f : B ⟶ G := originalCobleConductorNormalizationToStrictTransform K t hn hp
  let g : B ⟶ G := originalCobleGammaConormalAChart K
  let U := originalCobleCurvePuncturedOpen K
  let i : U.toScheme ⟶ G := originalCobleStrictTransformRightLeg K
  let _ : IsOpenImmersion i := originalCobleStrictTransformRightLeg_isOpenImmersion K
  let _ : IsOpenImmersion b := originalCobleConductorLocalizedToQ_isOpenImmersion K t
  let _ : IsProper h := originalCobleActualStrictTransformToCurve_isProper K
  let _ : IsDomain (Localization.Away (Polynomial.X : Polynomial K)) :=
    Localization.Away.isDomain Polynomial.X_ne_zero
  let _ : IsDomain (SrcA K) := Function.Injective.isDomain
    (AChart_gm K).toRingHom (AChart_gm K).injective
  let _ : IsReduced B := by
    change IsReduced (Spec (CommRingCat.of (SrcA K)))
    infer_instance
  let _ : IsSchemeTheoreticallyDominant r :=
    ⟨originalCobleConductorLocalizedToSource_kernel K t hn⟩
  let _ : IsAffineHom r := isAffineHom_of_isAffine r
  let _ : IsDominant r := inferInstance
  let a := Spec.map (CommRingCat.ofHom (actualImageFactorRing K))
  let j := originalY0SpecInclusion K
  have hf : f ≫ h = a ≫ j := (originalCobleStrictTransform_A_cartesian K t hn hp).w.symm
  have hg : g ≫ h = a ≫ j := originalCobleGammaConormalAChart_over_curve K
  have ha : r ≫ a = literalOriginalADenseImageChart K t0 :=
    literalOriginalADenseAffine_square K t0
  have hr : r ≫ (a ≫ j) = b :=
    (Category.assoc r a j).symm.trans (congrArg (fun v => v ≫ j) ha)
  have hrng : b.opensRange = literalSexticQuotientY0Open K ⊓ U :=
    originalCobleConductorLocalizedToQ_range K t hp
  have hi : i ≫ h = U.ι := originalCobleStrictTransformRightLeg_over_curve K
  have hiR : i.opensRange = h ⁻¹ᵁ U := originalCobleStrictTransformRightLeg_range K
  have compare (m : B ⟶ G) (hm : m ≫ h = a ≫ j) :
      Set.range (r ≫ m) ⊆ Set.range i := by
    rintro _ ⟨x,rfl⟩
    apply Scheme.Hom.mem_opensRange.mp
    rw [hiR]
    apply (Scheme.Hom.mem_preimage h).mpr
    have hx : b x ∈ b.opensRange := Scheme.Hom.mem_opensRange.mpr ⟨x,rfl⟩
    have hxU : b x ∈ U := by
      rw [hrng] at hx
      exact hx.2
    have heq : (r ≫ m) ≫ h = b :=
      (Category.assoc r m h).trans ((congrArg (fun v => r ≫ v) hm).trans hr)
    have hpt : h ((r ≫ m) x) = b x :=
      (Scheme.Hom.comp_apply _ _ _).symm.trans
        (congrArg (fun v : O ⟶ Q => v x) heq)
    exact hpt.symm ▸ hxU
  let rf : O ⟶ U.toScheme := IsOpenImmersion.lift i (r ≫ f) (compare f hf)
  let rg : O ⟶ U.toScheme := IsOpenImmersion.lift i (r ≫ g) (compare g hg)
  have hrf : rf ≫ i = r ≫ f := IsOpenImmersion.lift_fac i _ _
  have hrg : rg ≫ i = r ≫ g := IsOpenImmersion.lift_fac i _ _
  have hb (m : B ⟶ G) (s : O ⟶ U.toScheme) (hm : m ≫ h = a ≫ j)
      (hs : s ≫ i = r ≫ m) : s ≫ U.ι = b := by
    calc
      s ≫ U.ι = s ≫ (i ≫ h) := congrArg (fun v => s ≫ v) hi.symm
      _ = (s ≫ i) ≫ h := (Category.assoc _ _ _).symm
      _ = (r ≫ m) ≫ h := congrArg (fun v => v ≫ h) hs
      _ = r ≫ (m ≫ h) := Category.assoc _ _ _
      _ = r ≫ (a ≫ j) := congrArg (fun v => r ≫ v) hm
      _ = b := hr
  have hLift : rf = rg := (cancel_mono U.ι).mp ((hb f rf hf hrf).trans (hb g rg hg hrg).symm)
  exact ext_of_isDominant_of_isSeparated h (hf.trans hg.symm) r
    (hrf.symm.trans ((congrArg (fun v => v ≫ i) hLift).trans hrg))

theorem originalCobleCanonicalA_admits_twenty_factor_chart :
    ∃ t : actualReesIndex (OriginalCobleOldCoordinateCenter K),
      ∃ hn : originalCobleAffineNormalizationFromPlane K t.val ≠ 0,
      ∃ hp : (OriginalCobleOldCoordinateCenter K).map (originalCobleAffineNormalizationFromPlane K) =
        Ideal.span (Set.singleton (originalCobleAffineNormalizationFromPlane K t.val)),
      originalCobleAffineNormalizationFromPlane K t.val =
        actualAChartXZPolynomial K (originalCobleEulerAllBranchPolynomial K) ∧
      originalCobleConductorNormalizationToStrictTransform K t hn hp =
        originalCobleGammaConormalAChart K := by
  obtain ⟨t,hP,hn,hp⟩ := originalCobleOldCenter_has_literal_twenty_factor_index K
  exact ⟨t,hn,hp,hP,originalCobleConductorNormalizationToStrictTransform_eq_canonicalA K t hn hp⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
