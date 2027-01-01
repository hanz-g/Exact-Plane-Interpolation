import EPIPaperISexticOriginalCobleDVRSecondEulerMixedLocalizedPointAgreement
import EPIPaperISexticOriginalCobleDVRSecondWCommonNativeChartOrderedArrow

/-! The actual two local Euler arrows agree after the same genuine
common native τ principal localization. All scheme maps are the
original chosen R.E and actual second Rees pullback maps. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev I (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev B (V : (Y K).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K (v K) V
private abbrev i := originalCobleDVRSecondCenterInclusion K (v K)
private abbrev W (b : Bool) := originalCobleDVRSecondEulerActualCommonBinaryOpen K b
private abbrev T₀ (b : Bool) := originalCobleDVRSecondEulerActualCommonPlaneOpen K b
private abbrev f (V : (Y K).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K (v K) V
private abbrev π := originalCobleDVRFirstProjection K (v K)
private abbrev p := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev j (V : (Y K).affineOpens) := originalCobleDVRSecondCenterAffineChart K (v K) V
variable (A : D K) (Q : OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A)
variable (P : OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q)
variable (b : Bool) (T : OriginalCobleDVRSecondPhysicalAxisChosenData K (v K) b)
variable (V : (Y K).affineOpens) (h₀ : V≤U K A) (h₁ : V≤T.r.U)
variable (x : G K) (hx : i K x∈V.val)
variable (hW : ⊤≤(f K V)⁻¹ᵁ W K b) (hT : V.val≤(π K)⁻¹ᵁ T₀ K b)
private abbrev t := originalCobleDVRSecondEulerMixedTauIndex K b T V h₁ x hx
private abbrev ht := originalCobleDVRSecondEulerMixedTauIndex_reference K A Q b T V h₀ h₁ x hx
private abbrev N := nativeExceptionalChartRing (I K V) (t K b T V h₁ x hx)
private abbrev L := OriginalCobleDVRSecondEulerMixedReferenceLocalization K A Q b T V h₀ h₁ x hx
private abbrev ℓ : N K b T V h₁ x hx →+* L K A Q b T V h₀ h₁ x hx := algebraMap _ _
private abbrev l₀ := originalCobleDVRSecondWCommonNativeChartLeg K (v K) h₀ Q.t
  (t K b T V h₁ x hx) (ht K A Q b T V h₀ h₁ x hx)
private abbrev l₁ := originalCobleDVRSecondWCommonNativeChartLeg K (v K) h₁ T.r.tτ (t K b T V h₁ x hx) rfl
private abbrev m₀ := originalCobleDVRSecondEulerMixedReferencePointRingRead K A Q b T V h₀ h₁ x hx
private abbrev m₁ := originalCobleDVRSecondEulerMixedAxisPointRingRead K A Q b T V h₀ h₁ x hx
private abbrev δ₀ := originalCobleDVRActualGammaAFiniteEulerDelta K A
private abbrev δ₁ := originalCobleDVRSecondPhysicalAxisChosenShift K b T
private abbrev c := originalCobleDVRSecondPhysicalAxisChosenCorrection K b T
private abbrev z₀ := originalCobleDVRSecondW_localEulerProjection K (v K) (U K A) Q.t Q.s Q.R (δ₀ K A)
private abbrev z₁ := originalCobleDVRSecondPhysicalAxisChosenProjection K (v K) b T
abbrev originalCobleDVRSecondEulerMixedDenseAccess := Spec.map (CommRingCat.ofHom (ℓ K A Q b T V h₀ h₁ x hx))
private abbrev a := originalCobleDVRSecondEulerMixedDenseAccess K A Q b T V h₀ h₁ x hx

theorem originalCobleDVRSecondEulerMixedReferenceLocalArrow_read :
    let _ : Algebra K (B K (U K A)) := (originalCobleDVRSecondCentreActualKRing K (v K) (U K A)).toAlgebra
    a K A Q b T V h₀ h₁ x hx≫l₀ K A Q b T V h₀ h₁ x hx≫z₀ K A Q =
      Spec.map (CommRingCat.ofHom (m₀ K A Q b T V h₀ h₁ x hx))≫standardBinaryChartArrow (B K (U K A)) 0≫
      (standardBinaryEulerChangeIso (B K (U K A)) (δ₀ K A)).hom≫standardBinaryScalarProjection K (B K (U K A)) := by
  let _ : Algebra K (B K (U K A)) := (originalCobleDVRSecondCentreActualKRing K (v K) (U K A)).toAlgebra
  let E := Q.R.E.hom
  let F := (standardBinaryEulerChangeIso (B K (U K A)) (δ₀ K A)).hom≫standardBinaryScalarProjection K (B K (U K A))
  have he : l₀ K A Q b T V h₀ h₁ x hx≫E =
      Spec.map (CommRingCat.ofHom (originalCobleDVRSecondEulerMixedReferenceRingRead K A Q b T V h₀ h₁ x hx))≫
        standardBinaryChartArrow (B K (U K A)) 0 :=
    originalCobleDVRSecondWCommonNativeChartLeg_ordered_binary K (v K) h₀ Q.t Q.s Q.R (t K b T V h₁ x hx)
      (ht K A Q b T V h₀ h₁ x hx)
  change a K A Q b T V h₀ h₁ x hx≫l₀ K A Q b T V h₀ h₁ x hx≫E≫F=_
  calc
    _ = a K A Q b T V h₀ h₁ x hx≫(l₀ K A Q b T V h₀ h₁ x hx≫E)≫F := by simp only [Category.assoc]
    _ = _ := by
      rw [he,Category.assoc,← Spec.map_comp_assoc,← CommRingCat.ofHom_comp]

theorem originalCobleDVRSecondEulerMixedAxisLocalArrow_read :
    let _ : Algebra K (B K T.r.U) := (originalCobleDVRSecondCentreActualKRing K (v K) T.r.U).toAlgebra
    a K A Q b T V h₀ h₁ x hx≫l₁ K b T V h₁ x hx≫z₁ K b T =
      Spec.map (CommRingCat.ofHom (m₁ K A Q b T V h₀ h₁ x hx))≫standardBinaryChartArrow (B K T.r.U) 0≫
      (standardBinaryAffineNormalizeIso (B K T.r.U) T.a (c K b T)).hom≫
      (if b then standardBinaryEulerInfinityChangeIso (B K T.r.U) (δ₁ K b T)
        else standardBinaryEulerChangeIso (B K T.r.U) (δ₁ K b T)).hom≫standardBinaryScalarProjection K (B K T.r.U) := by
  let _ : Algebra K (B K T.r.U) := (originalCobleDVRSecondCentreActualKRing K (v K) T.r.U).toAlgebra
  let E := T.R.E.hom
  let F := (standardBinaryAffineNormalizeIso (B K T.r.U) T.a (c K b T)).hom≫
    (if b then standardBinaryEulerInfinityChangeIso (B K T.r.U) (δ₁ K b T)
      else standardBinaryEulerChangeIso (B K T.r.U) (δ₁ K b T)).hom≫standardBinaryScalarProjection K (B K T.r.U)
  have he : l₁ K b T V h₁ x hx≫E =
      Spec.map (CommRingCat.ofHom (originalCobleDVRSecondEulerMixedAxisRingRead K b T V h₁ x hx))≫
        standardBinaryChartArrow (B K T.r.U) 0 :=
    originalCobleDVRSecondWCommonNativeChartLeg_ordered_binary K (v K) h₁ T.r.tτ T.r.tg T.R (t K b T V h₁ x hx) rfl
  change a K A Q b T V h₀ h₁ x hx≫l₁ K b T V h₁ x hx≫z₁ K b T=_
  calc
    _ = a K A Q b T V h₀ h₁ x hx≫(l₁ K b T V h₁ x hx≫E)≫F := by
      change a K A Q b T V h₀ h₁ x hx≫l₁ K b T V h₁ x hx≫
        ((E≫(standardBinaryAffineNormalizeIso (B K T.r.U) T.a (c K b T)).hom)≫
        (if b then standardBinaryEulerInfinityChangeIso (B K T.r.U) (δ₁ K b T)
          else standardBinaryEulerChangeIso (B K T.r.U) (δ₁ K b T)).hom)≫
        standardBinaryScalarProjection K (B K T.r.U)=_
      simp only [F,Category.assoc]
    _ = _ := by
      rw [he,Category.assoc,← Spec.map_comp_assoc,← CommRingCat.ofHom_comp]

include P V h₀ h₁ x hx hW hT in
theorem originalCobleDVRSecondEulerMixedNativeLocalArrows_agree :
    pullback.fst (pullback.snd (j K (U K A)) (p K)) (pullback.snd (j K T.r.U) (p K))≫z₀ K A Q =
      pullback.snd (pullback.snd (j K (U K A)) (p K)) (pullback.snd (j K T.r.U) (p K))≫z₁ K b T := by
  let _ : IsDomain (L K A Q b T V h₀ h₁ x hx) :=
    originalCobleDVRSecondEulerMixedReferenceLocalization_domain K A Q P b T V h₀ h₁ x hx hW hT
  let _ : Nonempty (Spec (CommRingCat.of (L K A Q b T V h₀ h₁ x hx))) := inferInstance
  let _ : IsOpenImmersion (a K A Q b T V h₀ h₁ x hx) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (N K b T V h₁ x hx))
      (originalCobleDVRSecondEulerMixedReferenceRatio K A Q b T V h₀ h₁ x hx)
  have h := (originalCobleDVRSecondEulerMixedReferenceLocalArrow_read K A Q b T V h₀ h₁ x hx).trans
    ((originalCobleDVRSecondEulerMixedLocalizedPointAgreement K A Q P b T V h₀ h₁ x hx hW hT).trans
      (originalCobleDVRSecondEulerMixedAxisLocalArrow_read K A Q b T V h₀ h₁ x hx).symm)
  exact originalCobleDVRSecondWCommonNativeChartAccess_detects_Euler K (v K) h₀ h₁ Q.t T.r.tτ
    (t K b T V h₁ x hx) (ht K A Q b T V h₀ h₁ x hx) rfl (a K A Q b T V h₀ h₁ x hx) (z₀ K A Q) (z₁ K b T) h

end EPIPaperISexticProj.E0AlgebraicSpecialization
