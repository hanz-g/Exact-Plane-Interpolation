import EPIPaperISexticOriginalCobleDVRSecondGlobalNativePowerRestriction
import EPIPaperISexticOriginalCobleDVRSecondGlobalNativeExtendingProductOverlap
import EPIActualNativeSectionFrameRestrictionIdentity

/-! The actual included product section on the smaller original
principal chart, when its ambient frame is the same literal restriction,
is uniquely the restriction of the original product section. This is
checked in the native included module before pulling to W. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame EPI.ActualNativeLaurentChartReadback
open EPI.ActualNativeSectionSubopenFrame EPI.SchemeActualIdealTimesModule
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev a (U : (F K v).affineOpens) := originalCobleDVRSecondGlobalReesChart K v U
private abbrev n (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  ambientNativeChartArrow (I K v U) t
private abbrev b (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalDegreeOneArrow K v U t
private abbrev P (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K v U t).val
private abbrev S (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  CommRingCat.of (actualReesChart (I K v U) t)
private abbrev ρ {U V : (F K v).affineOpens} (h : V ≤ U) :=
  (originalCobleDVRSecondAffineRestriction K v h).hom
attribute [local instance] originalCobleDVRSecondGlobalReesChart_isOpenImmersion


open EPI.ActualAffineOpenSpecRingRead
private abbrev g (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) (q : ℕ) :=
  originalCobleDVRSecondGlobalNativeExceptionalPowerGenerator K v U t q


private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
private abbrev M (d q : ℕ) := originalCobleDVRSecondExtendingAmbient K v d q
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev inc (d q : ℕ) := originalCobleDVRSecondExtendingTargetInclusion K v d q
private abbrev J (q : ℕ) := ((originalCobleDVRSecondGlobalExceptionalInclusion K v).ker)^q
private abbrev L {U V : (F K v).affineOpens} (h : V ≤ U)
    (t : actualReesIndex (I K v U)) (s : actualReesIndex (I K v V))
    (hs : ρ K v h t.val = s.val) :=
  original_Coble_DVR_second_global_principal_open_restriction_le K v h t s hs

set_option maxRecDepth 1600 in
theorem original_Coble_DVR_second_native_product_section_restrict
    {U V : (F K v).affineOpens} (h : V ≤ U)
    (t : actualReesIndex (I K v U)) (s : actualReesIndex (I K v V))
    (hs : ρ K v h t.val = s.val) (d q : ℕ)
    (e : O (P K v U t).toScheme ≅ (M K v d q).restrict (P K v U t).ι)
    (b₀ : OriginalCobleNativeExtendingProductSection K v U t d q e)
    (b₁ : OriginalCobleNativeExtendingProductSection K v V s d q
      (restrictNativeFrame (M K v d q) (homOfLE (L K v h t s hs)) e)) :
    b₁.value = (B K v d q).presheaf.map (homOfLE (L K v h t s hs)).op b₀.value := by
  let h' := L K v h t s hs
  let f := homOfLE h'
  let E := restrictNativeFrame (M K v d q) f e
  let x := ambientCompatibleFrameSection (M K v d q) (P K v U t) e
  let y := ambientCompatibleFrameSection (M K v d q) (P K v V s) E
  let r := g K v U t q
  let r' := g K v V s q
  have hx : (M K v d q).presheaf.map f.op x = y :=
    (actual_over_site_frame_section_restrict (M K v d q) h' e).symm
  have hr : (X K v).presheaf.map f.op r = r' :=
    original_Coble_DVR_second_global_native_power_generator_restrict K v h t s hs q
  have hInc : (inc K v d q).app (P K v V s) ((B K v d q).presheaf.map f.op b₀.value) =
      r' • y :=
    (ConcreteCategory.congr_hom ((inc K v d q).mapPresheaf.naturality f.op) b₀.value).trans
      ((congrArg ((M K v d q).presheaf.map f.op).hom b₀.inclusion_eq).trans
        (((M K v d q).map_smul f r x).trans (congrArg₂ (· • ·) hr hx)))
  exact inclusion_app_injective (J K v q) (M K v d q) (P K v V s)
    (b₁.inclusion_eq.trans hInc.symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
