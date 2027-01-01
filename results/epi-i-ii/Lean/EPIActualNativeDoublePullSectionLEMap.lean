import EPIActualNativePulledProductSameInsertionSmallFrameValue

/-! Mapping through two genuine successive native pullbacks commutes
with native sections on arbitrary chosen smaller opens. This retains
the exact same map of modules on the old component. -/
noncomputable section
namespace EPI.ActualNativeRegularProductPullback
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_native_double_pull_section_LE_map
    {X Y Z : Scheme.{u}} (a : Y ⟶ X) (g : Z ⟶ Y)
    {M N : X.Modules} (e : M ⟶ N)
    (U : X.Opens) (V : Y.Opens) (T : Z.Opens)
    (hV : V ≤ a ⁻¹ᵁ U) (hT : T ≤ g ⁻¹ᵁ V) (s : Γ(M,U)) :
    ((pullback g).map ((pullback a).map e)).app T
      (actualNativePullSectionLE g ((pullback a).obj M) V T hT
        (actualNativePullSectionLE a M U V hV s)) =
      actualNativePullSectionLE g ((pullback a).obj N) V T hT
        (actualNativePullSectionLE a N U V hV (e.app U s)) :=
  (actual_native_pull_section_LE_map g ((pullback a).map e) V T hT
    (actualNativePullSectionLE a M U V hV s)).trans
      (congrArg (actualNativePullSectionLE g ((pullback a).obj N) V T hT)
        (actual_native_pull_section_LE_map a e U V hV s))

end EPI.ActualNativeRegularProductPullback
