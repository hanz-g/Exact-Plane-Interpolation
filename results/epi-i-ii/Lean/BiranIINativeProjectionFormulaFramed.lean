import BiranIINativeProjectionFormulaArrow
import BiranIINativeProjectionPureFrame
import EPIActualNativePullbackFrameAmbientSection

/-! The actual projection-formula map is an isomorphism when the
*base* factor is a line, with no local-freeness requirement on its
other factor or on the direct image. Its proof uses the literal
pulled frame of the same adjunction-pulled section. -/
namespace BiranII.NativeProjectionFormulaFramed
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open EPI.ActualPullbackOpenFrame EPI.ActualNativePulledFrameUnit
open EPI.ActualNativePullbackSections
open BiranII.NativeProjectionFormulaArrow BiranII.NativeProjectionPureFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_projection_formula_app_isIso
    {X Y : Scheme.{u}} (p : X ⟶ Y) (T : Y.Modules) (M : X.Modules)
    (U : Y.Opens) (e : O U.toScheme ≅ T.restrict U.ι) :
    IsIso ((nativeProjectionFormulaArrow p T M).app U) := by
  let P := (pullback p).obj T
  let N := (pushforward p).obj M
  let V := p ⁻¹ᵁ U
  let eP := pullbackOpenFrame p U T e
  let a : Γ(N,U) → Γ(siteTensor T N,U) := fun m =>
    pureSection T N U (ambientCompatibleFrameSection T U e) m
  let b : Γ(N,U) → Γ((pushforward p).obj (siteTensor P M),U) := fun m =>
    pureSection P M V (ambientCompatibleFrameSection P V eP) m
  let f := (nativeProjectionFormulaArrow p T M).app U
  have ha : Function.Bijective a := actual_native_pure_frame_section_bijective U T N e
  have hb : Function.Bijective b := actual_native_pure_frame_section_bijective V P M eP
  have h (m : Γ(N,U)) : f (a m) = b m := by
    exact (actual_native_projection_formula_on_pure p T M U
      (ambientCompatibleFrameSection T U e) m).trans
      (congrArg (fun s => pureSection P M V s m)
        (actual_pullback_open_frame_ambient_section p U T e).symm)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective f
  constructor
  · intro x y hxy
    obtain ⟨s,hs⟩ := ha.surjective x
    obtain ⟨t,ht⟩ := ha.surjective y
    have he : b s = b t :=
      (h s).symm.trans ((congrArg f.hom hs).trans (hxy.trans
        ((congrArg f.hom ht).symm.trans (h t))))
    exact hs.symm.trans ((congrArg a (hb.injective he)).trans ht)
  · intro y
    obtain ⟨m,hm⟩ := hb.surjective y
    exact ⟨a m,(h m).trans hm⟩

theorem actual_native_projection_formula_isIso
    {X Y : Scheme.{u}} (p : X ⟶ Y) (T : Y.Modules) (M : X.Modules)
    (hT : HasNativeCofinalFrames T) :
    IsIso (nativeProjectionFormulaArrow p T M) := by
  let f := nativeProjectionFormulaArrow p T M
  let B : {U : Y.Opens // Nonempty (O U.toScheme ≅ T.restrict U.ι)} → Y.Opens :=
    Subtype.val
  have hB : Opens.IsBasis (Set.range B) := by
    apply Opens.isBasis_iff_nbhd.mpr
    intro U y hy
    obtain ⟨V,hVU,hyV,he⟩ := hT U y hy
    exact ⟨V,⟨⟨V,he⟩,rfl⟩,hyV,hVU⟩
  have hIso (z : {U : Y.Opens // Nonempty (O U.toScheme ≅ T.restrict U.ι)}) :
      IsIso (f.app (B z)) := by
    obtain ⟨e⟩ := z.property
    exact actual_native_projection_formula_app_isIso p T M z.val e
  let A := siteTensor T ((pushforward p).obj M)
  let C := (pushforward p).obj (siteTensor ((pullback p).obj T) M)
  let ψ : (⟨A.presheaf,A.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat.{u} Y) ⟶
      ⟨C.presheaf,C.isSheaf⟩ := ObjectProperty.homMk f.mapPresheaf
  have : IsIso ψ := TopCat.Sheaf.isIso_iff_isIso_basis hB hIso
  have : IsIso ((TopCat.Sheaf.forget _ _).map ψ) := Functor.map_isIso _ _
  exact Scheme.Modules.Hom.isIso_iff_isIso_app.2 fun U =>
    NatIso.isIso_app_of_isIso ((TopCat.Sheaf.forget _ _).map ψ) (op U)

end
end BiranII.NativeProjectionFormulaFramed
