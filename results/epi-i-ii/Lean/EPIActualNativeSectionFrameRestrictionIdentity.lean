import EPIActualNativeComparedPullbackFrameRestriction
import EPIActualNativeSectionSubopenFrame

/-! The literal target generator chosen by the native product section
defines the same smaller-open frame as restricting the original basis. -/
noncomputable section
namespace EPI.ActualNativeSectionSubopenFrame
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame EPI.ActualHorizontalPullbackFrame
open EPI.ActualNativeLaurentChartReadback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf

private theorem native_frameHom_section_injective {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) :
    Function.Injective (frameHom M U) := by
  intro s t h
  let F := (M.restrict U.ι).unitHomEquivTop
  have he : restrictedBasisSection M U s = restrictedBasisSection M U t :=
    F.symm.injective h
  let i : U.ι ''ᵁ (⊤ : U.toScheme.Opens) ⟶ U := homOfLE (U.ι_image_le ⊤)
  have hd : i = eqToHom U.ι_image_top := Subsingleton.elim _ _
  let _ : IsIso i := by rw [hd]; infer_instance
  exact (ConcreteCategory.bijective_of_isIso (M.presheaf.map i.op)).injective
    ((ConcreteCategory.bijective_of_isIso (M.restrictAppIso U.ι ⊤).inv).injective he)

theorem actual_section_frame_ambient_value {X : Scheme.{u}} (M : X.Modules)
    (U : X.Opens) (s : Γ(M,U)) (hs : BasisOn M U s) :
    ambientCompatibleFrameSection M U (frameIso M U s hs) = s :=
  native_frameHom_section_injective M U
    ((ambientCompatibleFrameSection_hom M U (frameIso M U s hs)).trans (frameIso_hom M U s hs))

theorem actual_smaller_native_frame_eq_restrict_section_frame {X : Scheme.{u}} (M : X.Modules)
    {U V : X.Opens} (h : V ≤ U) (s : Γ(M,U)) (hs : BasisOn M U s) :
    actualNativeSectionSmallerOpenFrame M h s hs = restrictNativeFrame M (homOfLE h) (frameIso M U s hs) := by
  let E := frameIso M U s hs
  let e := restrictNativeFrame M (homOfLE h) E
  have hA : ambientCompatibleFrameSection M V e = M.presheaf.map (homOfLE h).op s :=
    (actual_over_site_frame_section_restrict M h E).trans
      (congrArg (M.presheaf.map (homOfLE h).op).hom (actual_section_frame_ambient_value M U s hs))
  apply Iso.ext
  exact (actualNativeSectionSmallerOpenFrame_hom M h s hs).trans
    ((congrArg (frameHom M V) hA.symm).trans (ambientCompatibleFrameSection_hom M V e))

theorem actual_smaller_native_frame_eq_restrict_compatible_frame {X : Scheme.{u}} (M : X.Modules)
    {U V : X.Opens} (h : V ≤ U) (E : O U.toScheme ≅ M.restrict U.ι) :
    actualNativeSectionSmallerOpenFrame M h (ambientCompatibleFrameSection M U E)
      (ambientCompatibleFrameSection_bijective M U E) = restrictNativeFrame M (homOfLE h) E := by
  let e := restrictNativeFrame M (homOfLE h) E
  apply Iso.ext
  exact (actualNativeSectionSmallerOpenFrame_hom M h _ _).trans
    ((congrArg (frameHom M V) (actual_over_site_frame_section_restrict M h E).symm).trans
      (ambientCompatibleFrameSection_hom M V e))

end EPI.ActualNativeSectionSubopenFrame
