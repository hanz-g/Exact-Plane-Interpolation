import EPIPaperISexticOriginalCobleDVRSecondNativeProductSectionRestriction

/-! The actual restricted native product section induces the same native basis frame, not a new local choice. -/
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
private abbrev P (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K v U t).val
private abbrev ρ {U V : (F K v).affineOpens} (h : V ≤ U) :=
  (originalCobleDVRSecondAffineRestriction K v h).hom
attribute [local instance] originalCobleDVRSecondGlobalReesChart_isOpenImmersion


private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
private abbrev M (d q : ℕ) := originalCobleDVRSecondExtendingAmbient K v d q
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev L {U V : (F K v).affineOpens} (h : V ≤ U)
    (t : actualReesIndex (I K v U)) (s : actualReesIndex (I K v V))
    (hs : ρ K v h t.val = s.val) :=
  original_Coble_DVR_second_global_principal_open_restriction_le K v h t s hs

set_option maxRecDepth 1600 in
theorem original_Coble_DVR_second_native_product_frame_restrict
    {U V : (F K v).affineOpens} (h : V ≤ U)
    (t : actualReesIndex (I K v U)) (s : actualReesIndex (I K v V))
    (hs : ρ K v h t.val = s.val) (d q : ℕ)
    (e : O (P K v U t).toScheme ≅ (M K v d q).restrict (P K v U t).ι)
    (b₀ : OriginalCobleNativeExtendingProductSection K v U t d q e)
    (b₁ : OriginalCobleNativeExtendingProductSection K v V s d q
      (restrictNativeFrame (M K v d q) (homOfLE (L K v h t s hs)) e)) :
    frameIso (B K v d q) (P K v V s) b₁.value b₁.basis =
      restrictNativeFrame (B K v d q) (homOfLE (L K v h t s hs))
        (frameIso (B K v d q) (P K v U t) b₀.value b₀.basis) := by
  let h' := L K v h t s hs
  have hb := original_Coble_DVR_second_native_product_section_restrict K v h t s hs d q e b₀ b₁
  have hE : frameIso (B K v d q) (P K v V s) b₁.value b₁.basis =
      actualNativeSectionSmallerOpenFrame (B K v d q) h' b₀.value b₀.basis := by
    apply Iso.ext
    exact (frameIso_hom _ _ _ _).trans
      ((congrArg (frameHom (B K v d q) (P K v V s)) hb).trans
        (actualNativeSectionSmallerOpenFrame_hom (B K v d q) h' b₀.value b₀.basis).symm)
  exact hE.trans (actual_smaller_native_frame_eq_restrict_section_frame
      (B K v d q) h' b₀.value b₀.basis)
end EPIPaperISexticProj.E0AlgebraicSpecialization
