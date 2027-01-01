import BiranIINativeClosedLineDiagramCore
import EPIActualNativePullbackSections

/-! Pointwise composition of the exact native section maps. The
adjunction-composition result is reused from I, not normalized
again over the underlying category of sheaves. -/
namespace BiranII.NativeClosedLineDiagram
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_composite_line_restrict_app
    {X Y Z : Scheme.{u}} (g : Y ⟶ X) (f : Z ⟶ Y) (M : X.Modules)
    (U : X.Opens) (s : Γ(M,U)) :
    (nativePushPullLineCompositeRestriction g f M).app U
      ((nativePushPullLineUnit g M).app U s) =
        (nativePushPullLineUnit (f ≫ g) M).app U s := by
  let W := (f ≫ g) ⁻¹ᵁ U
  let t := actualNativePullSection (f ≫ g) M U s
  let P := (pullback (f ≫ g)).obj M
  let e := (pullbackComp f g).app M
  have h := actualNativePullSection_comp g f M U s
  have h₀ : e.inv.app W t = actualNativePullSection f ((pullback g).obj M) (g ⁻¹ᵁ U)
      (actualNativePullSection g M U s) := h
  have hh : e.hom.app W (e.inv.app W t) = t :=
    congrArg (fun z : P ⟶ P => z.app W t) e.inv_hom_id
  have hEval :
      (nativePushPullLineCompositeRestriction g f M).app U
          ((nativePushPullLineUnit g M).app U s) =
        e.hom.app W (actualNativePullSection f ((pullback g).obj M) (g ⁻¹ᵁ U)
          (actualNativePullSection g M U s)) := by
    simp only [nativePushPullLineCompositeRestriction, Scheme.Modules.Hom.comp_app,
      Scheme.Modules.pushforward_map_app, Scheme.Modules.pushforwardComp_hom_app_app]
    let z := actualNativePullSection f ((pullback g).obj M) (g ⁻¹ᵁ U)
      (actualNativePullSection g M U s)
    let h₁ : Γ((pullback f).obj ((pullback g).obj M),W) ⟶ Γ(P,W) := e.hom.app W
    exact ConcreteCategory.congr_hom (Category.id_comp h₁) z
  exact hEval.trans ((congrArg (e.hom.app W).hom h₀.symm).trans hh)

theorem nativePushPullLineCompositeRestriction_unit {X Y Z : Scheme.{u}}
    (g : Y ⟶ X) (f : Z ⟶ Y) (M : X.Modules) :
    nativePushPullLineUnit g M ≫ nativePushPullLineCompositeRestriction g f M =
      nativePushPullLineUnit (f ≫ g) M := by
  apply Scheme.Modules.hom_ext
  intro U
  exact ConcreteCategory.hom_ext _ _ (actual_native_composite_line_restrict_app g f M U)

end
end BiranII.NativeClosedLineDiagram
