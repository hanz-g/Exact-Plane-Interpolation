import EPIPaperISexticOriginalCobleDVRSecondGlobalNativeExtendingTargetFrame
import EPIPaperISexticOriginalCobleDVRSecondGlobalAmbientOpenPowerTransition
import EPIActualNativeSectionSubopenFrame
import EPIActualIdealTimesModuleFrameTransition

/-! Native chart sections of the same original extending target change
on the actual ambient overlap by the product of the ambient frame
coefficient and the original W-power ratio. All cancellations take
place in the genuine included module before closed pullback. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace BiranII
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart
open EPI.ActualOpenModuleFrame EPI.ActualIdealTimesRegularFrame
open EPI.ActualNativeSectionSubopenFrame EPI.ActualIdealTimesModuleFrameTransition
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev V (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalPrincipalOpen K v U t
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev M (d q : ℕ) := originalCobleDVRSecondExtendingAmbient K v d q
private abbrev inc (d q : ℕ) := originalCobleDVRSecondExtendingTargetInclusion K v d q
private abbrev J (q : ℕ) := ((originalCobleDVRSecondGlobalExceptionalInclusion K v).ker)^q
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
private abbrev overlap (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U t s
private abbrev g (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) (q : ℕ) :=
  originalCobleDVRSecondGlobalNativeExceptionalPowerGenerator K v U t q

structure OriginalCobleNativeExtendingProductSection
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) (d q : ℕ)
    (e : O (V K v U t).val.toScheme ≅ (M K v d q).restrict (V K v U t).val.ι) where
  value : Γ(B K v d q,(V K v U t).val)
  inclusion_eq : (inc K v d q).app (V K v U t).val value =
    g K v U t q • ambientCompatibleFrameSection (M K v d q) (V K v U t).val e
  basis : BasisOn (B K v d q) (V K v U t).val value

def originalCobleDVRSecondNativeExtendingProductSection
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U))
    (hD : IsDomain Γ(F K v,U.val)) (d q : ℕ)
    (e : O (V K v U t).val.toScheme ≅ (M K v d q).restrict (V K v U t).val.ι) :
    OriginalCobleNativeExtendingProductSection K v U t d q e := by
  have h := originalCobleDVRSecondGlobalNativeExceptionalPowerGenerator_principal K v U t hD q
  let hx := exists_actualIdealTimesModule_regular_frame
    (J K v q) (M K v d q) (V K v U t) (g K v U t q) h.1.left h.2 e
  let s := Classical.choose hx
  let hs := Classical.choose_spec hx
  exact ⟨s,hs.1,hs.2⟩

abbrev originalCobleNativeExtendingProductSection_frame
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) (d q : ℕ)
    (e : O (V K v U t).val.toScheme ≅ (M K v d q).restrict (V K v U t).val.ι)
    (s : OriginalCobleNativeExtendingProductSection K v U t d q e)
    (W : (X K v).Opens) (hW : W ≤ (V K v U t).val) :
    O W.toScheme ≅ (B K v d q).restrict W.ι :=
  actualNativeSectionSmallerOpenFrame (B K v d q) hW s.value s.basis

abbrev originalCobleNativeExtendingAmbientFrame_on_smaller_open
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) (d q : ℕ)
    (e : O (V K v U t).val.toScheme ≅ (M K v d q).restrict (V K v U t).val.ι)
    (W : (X K v).Opens) (hW : W ≤ (V K v U t).val) :
    O W.toScheme ≅ (M K v d q).restrict W.ι :=
  actualNativeSectionSmallerOpenFrame (M K v d q) hW
    (ambientCompatibleFrameSection (M K v d q) (V K v U t).val e)
    (ambientCompatibleFrameSection_bijective (M K v d q) (V K v U t).val e)

theorem originalCobleNativeExtendingProductFrame_scalar_on_smaller_open
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) (d q : ℕ)
    (e : O (V K v U t).val.toScheme ≅ (M K v d q).restrict (V K v U t).val.ι)
    (s : OriginalCobleNativeExtendingProductSection K v U t d q e)
    (W : (X K v).Opens) (hW : W ≤ (V K v U t).val) :
    (originalCobleNativeExtendingProductSection_frame K v U t d q e s W hW).hom ≫
        (restrictFunctor W.ι).map (inc K v d q) =
      (O W.toScheme).globalSectionsSmul
        (W.topIso.inv ((X K v).presheaf.map (homOfLE hW).op (g K v U t q))) ≫
      (originalCobleNativeExtendingAmbientFrame_on_smaller_open K v U t d q e W hW).hom :=
  actualNativeSectionSmallerOpenFrame_scalar (inc K v d q) hW s.value
    (ambientCompatibleFrameSection (M K v d q) (V K v U t).val e) s.basis
    (ambientCompatibleFrameSection_bijective (M K v d q) (V K v U t).val e)
    (g K v U t q) s.inclusion_eq

theorem originalCobleNativeExtendingProductFrame_transition_on_actual_overlap
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) (d q : ℕ)
    (ht : overlap K v U t s ≤ (V K v U t).val)
    (hs : overlap K v U t s ≤ (V K v U s).val)
    (e₀ : O (V K v U t).val.toScheme ≅ (M K v d q).restrict (V K v U t).val.ι)
    (e₁ : O (V K v U s).val.toScheme ≅ (M K v d q).restrict (V K v U s).val.ι)
    (a₀ : OriginalCobleNativeExtendingProductSection K v U t d q e₀)
    (a₁ : OriginalCobleNativeExtendingProductSection K v U s d q e₁)
    (r : Γ((overlap K v U t s).toScheme,⊤))
    (hm : (originalCobleNativeExtendingAmbientFrame_on_smaller_open
        K v U s d q e₁ (overlap K v U t s) hs).hom =
      (O (overlap K v U t s).toScheme).globalSectionsSmul r ≫
      (originalCobleNativeExtendingAmbientFrame_on_smaller_open
        K v U t d q e₀ (overlap K v U t s) ht).hom) :
    let W := overlap K v U t s
    let C := originalCobleDVRSecondGlobalAmbientNativeOverlapCoordinates K v U t s
    let z := W.topIso.inv (C.inv (reesOverlapLeftRing (I K v U) t s
      (reesChartRatio (I K v U) t s)))
    (originalCobleNativeExtendingProductSection_frame K v U s d q e₁ a₁ W hs).hom =
      (O W.toScheme).globalSectionsSmul (z^q*r) ≫
        (originalCobleNativeExtendingProductSection_frame K v U t d q e₀ a₀ W ht).hom := by
  let W := overlap K v U t s
  let C := originalCobleDVRSecondGlobalAmbientNativeOverlapCoordinates K v U t s
  let z := C.inv (reesOverlapLeftRing (I K v U) t s (reesChartRatio (I K v U) t s))
  let b₀ := (X K v).presheaf.map (homOfLE ht).op (g K v U t q)
  let b₁ := (X K v).presheaf.map (homOfLE hs).op (g K v U s q)
  have hG : b₁ = z^q * b₀ :=
    originalCobleDVRSecondGlobalAmbientNativeOverlap_generator_transition K v U t s q ht hs
  have hG' : W.topIso.inv b₁ = (W.topIso.inv z)^q * W.topIso.inv b₀ :=
    (congrArg W.topIso.inv hG).trans (by rw [map_mul,map_pow])
  exact actual_product_restricted_frame_transition (J K v q) (M K v d q) W _ _ _ _
    (W.topIso.inv b₀) (W.topIso.inv b₁) ((W.topIso.inv z)^q) r
    (originalCobleNativeExtendingProductFrame_scalar_on_smaller_open K v U t d q e₀ a₀ W ht)
    (originalCobleNativeExtendingProductFrame_scalar_on_smaller_open K v U s d q e₁ a₁ W hs)
    hG' hm

end EPIPaperISexticProj.E0AlgebraicSpecialization
