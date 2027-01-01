import EPIPaperISexticOriginalCobleDVRActualGammaATranslatedFiniteEulerProjection
import EPIPaperISexticOriginalCobleDVRSecondWProjectiveDenseOverlap

/-! The nonempty principal localization at the actual finite Γ_A
native τ-ratio is a dense open of the genuine pullback of W over Γ_A.
It retains the same chosen native τ ring and maps through the very
same finite pullback isomorphism. The whole scheme-map comparison
is detected there, not on a replacement rational-point space. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualTranslatedEulerCechArc K (1 : K)
private abbrev D := OriginalCobleDVRActualGammaATranslatedEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaATranslatedFrameUnitOpen K A
private abbrev I (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev B (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev Q₀ (A : D K) := OriginalCobleDVRActualGammaATranslatedReferenceOrderedData K A
private abbrev a := originalCobleGammaConormalAChart K
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)

abbrev originalCobleDVRActualGammaATranslatedWholeTauRing (A : D K) (Q : Q₀ K A) :=
  nativeExceptionalChartRing (I K A) Q.t

abbrev originalCobleDVRActualGammaATranslatedWholeTauRatio (A : D K) (Q : Q₀ K A) :
    originalCobleDVRActualGammaATranslatedWholeTauRing K A Q :=
  nativeExceptionalChartQuotient (I K A) Q.t (reesChartRatio (I K A) Q.t Q.s)

abbrev OriginalCobleDVRActualGammaATranslatedWholeTauLocalization (A : D K) (Q : Q₀ K A) :=
  Localization.Away (originalCobleDVRActualGammaATranslatedWholeTauRatio K A Q)

private abbrev N (A : D K) (Q : Q₀ K A) := originalCobleDVRActualGammaATranslatedWholeTauRing K A Q
private abbrev w (A : D K) (Q : Q₀ K A) := originalCobleDVRActualGammaATranslatedWholeTauRatio K A Q
private abbrev L (A : D K) (Q : Q₀ K A) := OriginalCobleDVRActualGammaATranslatedWholeTauLocalization K A Q

theorem originalCobleDVRActualGammaA_translated_whole_tau_ring_domain
    (A : D K) (Q : Q₀ K A) : IsDomain (N K A Q) := by
  obtain ⟨e,_,_⟩ := originalCobleDVRActualGammaATranslatedFrameUnitSection_original_coefficient_iso K A
  let _ : IsDomain (Localization.Away (Polynomial.X : Polynomial K)) :=
    Localization.Away.isDomain Polynomial.X_ne_zero
  let _ : IsDomain (SrcA K) := Function.Injective.isDomain
    (AChart_gm K).toRingHom (AChart_gm K).injective
  let _ : IsDomain (B K A) := Function.Injective.isDomain e.toRingHom e.injective
  exact Function.Injective.isDomain Q.R.e₀.toRingHom Q.R.e₀.injective

theorem originalCobleDVRActualGammaA_translated_whole_tau_ratio_ne_zero
    (A : D K) (Q : Q₀ K A) : w K A Q≠0 := by
  obtain ⟨e,_,_⟩ := originalCobleDVRActualGammaATranslatedFrameUnitSection_original_coefficient_iso K A
  let _ : IsDomain (Localization.Away (Polynomial.X : Polynomial K)) :=
    Localization.Away.isDomain Polynomial.X_ne_zero
  let _ : IsDomain (SrcA K) := Function.Injective.isDomain
    (AChart_gm K).toRingHom (AChart_gm K).injective
  let _ : IsDomain (B K A) := Function.Injective.isDomain e.toRingHom e.injective
  intro h
  exact Polynomial.X_ne_zero (Q.R.e₀X.symm.trans ((congrArg Q.R.e₀ h).trans (map_zero Q.R.e₀)))

abbrev originalCobleDVRActualGammaATranslatedWholeTauDenseAccess (A : D K) (Q : Q₀ K A) :
    Spec (CommRingCat.of (L K A Q)) ⟶ pullback (a K) (q K) :=
  Spec.map (CommRingCat.ofHom (algebraMap (N K A Q) (L K A Q)))≫
    nativeExceptionalFibreChart (I K A) Q.t≫
    (originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K (v K) (U K A)).isoPullback.hom≫
    (originalCobleDVRActualGammaATranslatedFiniteEulerPullbackIso K A Q).inv

theorem originalCobleDVRActualGammaATranslatedWholeTauDenseAccess_to_native (A : D K) (Q : Q₀ K A) :
    originalCobleDVRActualGammaATranslatedWholeTauDenseAccess K A Q≫
        (originalCobleDVRActualGammaATranslatedFiniteEulerPullbackIso K A Q).hom =
    Spec.map (CommRingCat.ofHom (algebraMap (N K A Q) (L K A Q)))≫
      nativeExceptionalFibreChart (I K A) Q.t≫
      (originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K (v K) (U K A)).isoPullback.hom := by
  simp only [originalCobleDVRActualGammaATranslatedWholeTauDenseAccess,Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem originalCobleDVRActualGammaATranslatedWholeTauDenseAccess_open
    (A : D K) (Q : Q₀ K A) : IsOpenImmersion (originalCobleDVRActualGammaATranslatedWholeTauDenseAccess K A Q) := by
  let l := Spec.map (CommRingCat.ofHom (algebraMap (N K A Q) (L K A Q)))
  let c := nativeExceptionalFibreChart (I K A) Q.t
  let e := (originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K (v K) (U K A)).isoPullback.hom
  let h := (originalCobleDVRActualGammaATranslatedFiniteEulerPullbackIso K A Q).inv
  let _ : IsOpenImmersion l := Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (N K A Q)) (w K A Q)
  let _ : IsOpenImmersion c := nativeExceptionalFibreChart_openImmersion (I K A) Q.t
  let _ : IsOpenImmersion e := inferInstance
  let _ : IsOpenImmersion h := inferInstance
  change IsOpenImmersion (l≫c≫e≫h)
  exact IsOpenImmersion.comp l (c≫e≫h)

theorem originalCobleDVRActualGammaATranslatedWholeTauDenseAccess_nonempty
    (A : D K) (Q : Q₀ K A) : Nonempty (Spec (CommRingCat.of (L K A Q))) := by
  let _ : IsDomain (N K A Q) := originalCobleDVRActualGammaA_translated_whole_tau_ring_domain K A Q
  let _ : IsDomain (L K A Q) := Localization.Away.isDomain (originalCobleDVRActualGammaA_translated_whole_tau_ratio_ne_zero K A Q)
  infer_instance

theorem originalCobleDVRActualGammaATranslatedWholeTauDenseAccess_detects_projective_map
    (A : D K) (Q : Q₀ K A) (f g : pullback (a K) (q K) ⟶ standardBinaryProj K)
    (h : originalCobleDVRActualGammaATranslatedWholeTauDenseAccess K A Q≫f=
      originalCobleDVRActualGammaATranslatedWholeTauDenseAccess K A Q≫g) : f=g := by
  let T := Spec (CommRingCat.of (L K A Q))
  let i := originalCobleDVRActualGammaATranslatedWholeTauDenseAccess K A Q
  let _ : Nonempty T := originalCobleDVRActualGammaATranslatedWholeTauDenseAccess_nonempty K A Q
  let P : Scheme.{u} := pullback (a K) (q K)
  let _ : Nonempty P := ⟨i (Classical.choice (inferInstance : Nonempty T))⟩
  let _ : IsOpenImmersion (a K) := originalCobleGammaConormalAChart_isOpenImmersion K
  let _ : IsIntegral (OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)) :=
    originalCobleDVRSecondGlobalW_isIntegral K (v K)
  let _ : IsOpenImmersion (pullback.snd (a K) (q K)) := inferInstance
  let _ : IsIntegral (pullback (a K) (q K)) := isIntegral_of_isOpenImmersion (pullback.snd (a K) (q K))
  let _ : IsOpenImmersion i := originalCobleDVRActualGammaATranslatedWholeTauDenseAccess_open K A Q
  have hd : Dense (Set.range (i : T → P)) :=
    (IsOpenImmersion.isOpen_range i).dense (Set.range_nonempty i)
  let _ : IsDominant i := (isDominant_iff i).mpr hd
  exact ext_of_isDominant i h

end EPIPaperISexticProj.E0AlgebraicSpecialization
