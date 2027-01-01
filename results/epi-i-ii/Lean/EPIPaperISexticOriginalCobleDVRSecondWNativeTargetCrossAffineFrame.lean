import EPIPaperISexticOriginalCobleDVRSecondNativeProductFrameRestriction
import EPIPaperISexticOriginalCobleDVRSecondWNativeTargetPhysicalFrame

/-! Actual normalized target frame commutes with native cross-first-affine restriction, after using the same normalized ambient frame on the actual smaller W open. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame EPI.ActualNativeLaurentChartReadback
open EPI.ActualNativeSectionSubopenFrame EPI.SchemeActualIdealTimesModule
open EPI.ActualHorizontalPullbackFrame EPI.ActualNativeProductFrameReplacement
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

private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev c := originalCobleDVRSecondCentralToGlobal K v
private abbrev w := originalCobleDVRSecondGlobalWToCentral K v
private abbrev f := originalCobleDVRSecondGlobalWToSecond K v
private abbrev MW (d q : ℕ) := (AlgebraicGeometry.Scheme.Modules.pullback (w K v)).obj ((AlgebraicGeometry.Scheme.Modules.pullback (c K v)).obj (M K v d q))
private abbrev BW (d q : ℕ) := (AlgebraicGeometry.Scheme.Modules.pullback (w K v)).obj ((AlgebraicGeometry.Scheme.Modules.pullback (c K v)).obj (B K v d q))

set_option maxRecDepth 1600 in
theorem original_Coble_W_native_target_physical_frame_cross_affine_restriction
    {U V : (F K v).affineOpens} (h : V ≤ U)
    (t : actualReesIndex (I K v U)) (s : actualReesIndex (I K v V))
    (hs : ρ K v h t.val = s.val) (d q : ℕ)
    (e : O (P K v U t).toScheme ≅ (M K v d q).restrict (P K v U t).ι)
    (b₀ : OriginalCobleNativeExtendingProductSection K v U t d q e)
    (b₁ : OriginalCobleNativeExtendingProductSection K v V s d q
      (restrictNativeFrame (M K v d q) (homOfLE (L K v h t s hs)) e))
    (S : (W K v).Opens) (l : S ≤ (f K v) ⁻¹ᵁ P K v V s)
    (a : O S.toScheme ≅ (MW K v d q).restrict S.ι) :
    originalCobleWNativeTargetFrameOnPhysicalOpen K v V s d q
      (restrictNativeFrame (M K v d q) (homOfLE (L K v h t s hs)) e) b₁ S l a =
    originalCobleWNativeTargetFrameOnPhysicalOpen K v U t d q e b₀ S
      (l.trans ((f K v).preimage_mono (L K v h t s hs))) a := by
  let h' := L K v h t s hs
  let k := (f K v).preimage_mono h'
  let e₁ := restrictNativeFrame (M K v d q) (homOfLE h') e
  let A₀ := originalCobleDVRSecondW_ambient_raw_frame K v d q (P K v U t) e
  let A₁ := originalCobleDVRSecondW_ambient_raw_frame K v d q (P K v V s) e₁
  let F₀ := frameIso (B K v d q) (P K v U t) b₀.value b₀.basis
  let F₁ := frameIso (B K v d q) (P K v V s) b₁.value b₁.basis
  let B₀ := originalCobleDVRSecondW_target_frame_via_ambient K v d q (P K v U t) F₀
  let B₁ := originalCobleDVRSecondW_target_frame_via_ambient K v d q (P K v V s) F₁
  have ha : restrictNativeFrame (MW K v d q) (homOfLE k) A₀ = A₁ :=
    compared_pullback_frame_restrict_native (f K v) h' (M K v d q) (MW K v d q)
      (originalCobleDVRSecondW_ambient_via_composite K v d q) e
  have hp : F₁ = restrictNativeFrame (B K v d q) (homOfLE h') F₀ :=
    original_Coble_DVR_second_native_product_frame_restrict K v h t s hs d q e b₀ b₁
  have hb : restrictNativeFrame (BW K v d q) (homOfLE k) B₀ = B₁ :=
    (compared_pullback_frame_restrict_native (f K v) h' (B K v d q) (BW K v d q)
      (originalCobleDVRSecondW_target_via_ambient K v d q) F₀).trans
      (congrArg (originalCobleDVRSecondW_target_frame_via_ambient K v d q (P K v V s)) hp.symm)
  have ha' := (congrArg (restrictNativeFrame (MW K v d q) (homOfLE l)) ha.symm).trans
    (actual_over_site_frame_restrict_nested (MW K v d q) l k A₀)
  have hb' := (congrArg (restrictNativeFrame (BW K v d q) (homOfLE l)) hb.symm).trans
    (actual_over_site_frame_restrict_nested (BW K v d q) l k B₀)
  exact congrArg₂ (fun r z => replaceNativeProductHorizontalFrame r a z) ha' hb'

end EPIPaperISexticProj.E0AlgebraicSpecialization
