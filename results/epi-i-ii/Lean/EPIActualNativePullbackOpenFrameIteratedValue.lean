import EPIActualNativePullbackFrameAmbientSection

/-! The SAME actual pulled frame through a composite scheme arrow
is the iterated pulling of that frame, via the official native
pullbackComp. A section equality suffices and avoids an enormous
nested iso equality. -/
noncomputable section
namespace EPI.ActualNativePulledFrameUnit
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_pullback_open_frame_iterated_value
    {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) (M : X.Modules) (U : X.Opens)
    (a : O U.toScheme ≅ M.restrict U.ι) :
    let V := f ⁻¹ᵁ U
    let W := g ⁻¹ᵁ V
    ((pullbackComp g f).inv.app M).app W
      (ambientCompatibleFrameSection ((pullback (g≫f)).obj M) W (pullbackOpenFrame (g≫f) U M a)) =
      ambientCompatibleFrameSection ((pullback g).obj ((pullback f).obj M)) W
        (pullbackOpenFrame g V ((pullback f).obj M) (pullbackOpenFrame f U M a)) := by
  let V := f ⁻¹ᵁ U
  let W := g ⁻¹ᵁ V
  let E := (pullbackComp g f).app M
  let a₀ := ambientCompatibleFrameSection M U a
  have hComp : E.inv.app W (actualNativePullSection (g≫f) M U a₀) =
      actualNativePullSection g ((pullback f).obj M) V (actualNativePullSection f M U a₀) :=
    actualNativePullSection_comp f g M U a₀
  have h₁ := actual_pullback_open_frame_ambient_section (g≫f) U M a
  have h₂ := actual_pullback_open_frame_ambient_section f U M a
  have h₃ := actual_pullback_open_frame_ambient_section g V ((pullback f).obj M) (pullbackOpenFrame f U M a)
  exact (congrArg (E.inv.app W).hom h₁).trans
    (hComp.trans ((congrArg (actualNativePullSection g ((pullback f).obj M) V) h₂.symm).trans h₃.symm))

end EPI.ActualNativePulledFrameUnit
