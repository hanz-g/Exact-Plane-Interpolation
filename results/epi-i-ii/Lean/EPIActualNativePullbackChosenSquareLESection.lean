import EPIActualNativePullbackSquareLESection
/-! A native pullback square section readback with the chosen actual
comparison supplied by equality. The substitution happens before
specialization to actual marked geometry. -/
noncomputable section
namespace EPI.ActualNativePullbackSections
open AlgebraicGeometry CategoryTheory Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_native_pullback_square_LE_section_of_chosen_comparison
    {X Y Z W : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (b : W ⟶ X) (a : Z ⟶ W) (h : g≫f=a≫b) (M : X.Modules)
    (e : (pullback g).obj ((pullback f).obj M) ≅ (pullback a).obj ((pullback b).obj M))
    (he : e = (pullbackComp g f).app M ≪≫ (pullbackCongr h).app M ≪≫
      ((pullbackComp a b).app M).symm)
    (U : X.Opens) (V : Y.Opens) (V' : W.Opens) (T : Z.Opens)
    (hV : V ≤ f ⁻¹ᵁ U) (hT : T ≤ g ⁻¹ᵁ V)
    (hV' : V' ≤ b ⁻¹ᵁ U) (hT' : T ≤ a ⁻¹ᵁ V')
    (s : Γ(M,U)) :
    e.hom.app T (actualNativePullSectionLE g ((pullback f).obj M) V T hT
      (actualNativePullSectionLE f M U V hV s)) =
      actualNativePullSectionLE a ((pullback b).obj M) V' T hT'
        (actualNativePullSectionLE b M U V' hV' s) := by
  rw [he]
  exact actual_native_pullback_square_LE_section f g b a h M U V V' T hV hT hV' hT' s

end EPI.ActualNativePullbackSections
