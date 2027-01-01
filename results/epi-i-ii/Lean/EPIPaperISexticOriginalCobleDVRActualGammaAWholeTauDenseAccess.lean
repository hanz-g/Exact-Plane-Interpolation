import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteEulerProjection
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
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev I (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev B (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev Q₀ (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev a := originalCobleGammaConormalAChart K
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)

abbrev originalCobleDVRActualGammaAWholeTauRing (A : D K) (Q : Q₀ K A) :=
  nativeExceptionalChartRing (I K A) Q.t

abbrev originalCobleDVRActualGammaAWholeTauRatio (A : D K) (Q : Q₀ K A) :
    originalCobleDVRActualGammaAWholeTauRing K A Q :=
  nativeExceptionalChartQuotient (I K A) Q.t (reesChartRatio (I K A) Q.t Q.s)

abbrev OriginalCobleDVRActualGammaAWholeTauLocalization (A : D K) (Q : Q₀ K A) :=
  Localization.Away (originalCobleDVRActualGammaAWholeTauRatio K A Q)

private abbrev N (A : D K) (Q : Q₀ K A) := originalCobleDVRActualGammaAWholeTauRing K A Q
private abbrev w (A : D K) (Q : Q₀ K A) := originalCobleDVRActualGammaAWholeTauRatio K A Q
private abbrev L (A : D K) (Q : Q₀ K A) := OriginalCobleDVRActualGammaAWholeTauLocalization K A Q

theorem originalCobleDVRActualGammaA_whole_tau_ring_domain
    (A : D K) (Q : Q₀ K A) : IsDomain (N K A Q) := by
  obtain ⟨e,_,_⟩ := originalCobleDVRActualGammaAFrameUnitSection_original_coefficient_iso K A
  let _ : IsDomain (Localization.Away (Polynomial.X : Polynomial K)) :=
    Localization.Away.isDomain Polynomial.X_ne_zero
  let _ : IsDomain (SrcA K) := Function.Injective.isDomain
    (AChart_gm K).toRingHom (AChart_gm K).injective
  let _ : IsDomain (B K A) := Function.Injective.isDomain e.toRingHom e.injective
  exact Function.Injective.isDomain Q.R.e₀.toRingHom Q.R.e₀.injective

theorem originalCobleDVRActualGammaA_whole_tau_ratio_ne_zero
    (A : D K) (Q : Q₀ K A) : w K A Q≠0 := by
  obtain ⟨e,_,_⟩ := originalCobleDVRActualGammaAFrameUnitSection_original_coefficient_iso K A
  let _ : IsDomain (Localization.Away (Polynomial.X : Polynomial K)) :=
    Localization.Away.isDomain Polynomial.X_ne_zero
  let _ : IsDomain (SrcA K) := Function.Injective.isDomain
    (AChart_gm K).toRingHom (AChart_gm K).injective
  let _ : IsDomain (B K A) := Function.Injective.isDomain e.toRingHom e.injective
  intro h
  exact Polynomial.X_ne_zero (Q.R.e₀X.symm.trans ((congrArg Q.R.e₀ h).trans (map_zero Q.R.e₀)))

abbrev originalCobleDVRActualGammaAWholeTauDenseAccess (A : D K) (Q : Q₀ K A) :
    Spec (CommRingCat.of (L K A Q)) ⟶ pullback (a K) (q K) :=
  Spec.map (CommRingCat.ofHom (algebraMap (N K A Q) (L K A Q)))≫
    nativeExceptionalFibreChart (I K A) Q.t≫
    (originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K (v K) (U K A)).isoPullback.hom≫
    (originalCobleDVRActualGammaAFiniteEulerPullbackIso K A Q).inv

theorem originalCobleDVRActualGammaAWholeTauDenseAccess_to_native (A : D K) (Q : Q₀ K A) :
    originalCobleDVRActualGammaAWholeTauDenseAccess K A Q≫
        (originalCobleDVRActualGammaAFiniteEulerPullbackIso K A Q).hom =
    Spec.map (CommRingCat.ofHom (algebraMap (N K A Q) (L K A Q)))≫
      nativeExceptionalFibreChart (I K A) Q.t≫
      (originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K (v K) (U K A)).isoPullback.hom := by
  simp only [originalCobleDVRActualGammaAWholeTauDenseAccess,Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem originalCobleDVRActualGammaAWholeTauDenseAccess_open
    (A : D K) (Q : Q₀ K A) : IsOpenImmersion (originalCobleDVRActualGammaAWholeTauDenseAccess K A Q) := by
  let l := Spec.map (CommRingCat.ofHom (algebraMap (N K A Q) (L K A Q)))
  let c := nativeExceptionalFibreChart (I K A) Q.t
  let e := (originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K (v K) (U K A)).isoPullback.hom
  let h := (originalCobleDVRActualGammaAFiniteEulerPullbackIso K A Q).inv
  let _ : IsOpenImmersion l := Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (N K A Q)) (w K A Q)
  let _ : IsOpenImmersion c := nativeExceptionalFibreChart_openImmersion (I K A) Q.t
  let _ : IsOpenImmersion e := inferInstance
  let _ : IsOpenImmersion h := inferInstance
  change IsOpenImmersion (l≫c≫e≫h)
  exact IsOpenImmersion.comp l (c≫e≫h)

theorem originalCobleDVRActualGammaAWholeTauDenseAccess_nonempty
    (A : D K) (Q : Q₀ K A) : Nonempty (Spec (CommRingCat.of (L K A Q))) := by
  let _ : IsDomain (N K A Q) := originalCobleDVRActualGammaA_whole_tau_ring_domain K A Q
  let _ : IsDomain (L K A Q) := Localization.Away.isDomain (originalCobleDVRActualGammaA_whole_tau_ratio_ne_zero K A Q)
  infer_instance

theorem originalCobleDVRActualGammaAWholeTauDenseAccess_detects_projective_map
    (A : D K) (Q : Q₀ K A) (f g : pullback (a K) (q K) ⟶ standardBinaryProj K)
    (h : originalCobleDVRActualGammaAWholeTauDenseAccess K A Q≫f=
      originalCobleDVRActualGammaAWholeTauDenseAccess K A Q≫g) : f=g := by
  let T := Spec (CommRingCat.of (L K A Q))
  let i := originalCobleDVRActualGammaAWholeTauDenseAccess K A Q
  let _ : Nonempty T := originalCobleDVRActualGammaAWholeTauDenseAccess_nonempty K A Q
  let P : Scheme.{u} := pullback (a K) (q K)
  let _ : Nonempty P := ⟨i (Classical.choice (inferInstance : Nonempty T))⟩
  let _ : IsOpenImmersion (a K) := originalCobleGammaConormalAChart_isOpenImmersion K
  let _ : IsIntegral (OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)) :=
    originalCobleDVRSecondGlobalW_isIntegral K (v K)
  let _ : IsOpenImmersion (pullback.snd (a K) (q K)) := inferInstance
  let _ : IsIntegral (pullback (a K) (q K)) := isIntegral_of_isOpenImmersion (pullback.snd (a K) (q K))
  let _ : IsOpenImmersion i := originalCobleDVRActualGammaAWholeTauDenseAccess_open K A Q
  have hd : Dense (Set.range (i : T → P)) :=
    (IsOpenImmersion.isOpen_range i).dense (Set.range_nonempty i)
  let _ : IsDominant i := (isDominant_iff i).mpr hd
  exact ext_of_isDominant i h

end EPIPaperISexticProj.E0AlgebraicSpecialization
