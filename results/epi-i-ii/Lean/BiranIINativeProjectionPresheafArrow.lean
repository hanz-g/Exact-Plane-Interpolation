import BiranIINativeProjectionSectionLinear
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal

/-! Assemble the literal projection pairing on the actual presheaf,
before sheafification. Naturality is checked on the genuine pure
sections using the original pullback adjunction's restriction. -/
namespace BiranII.NativeProjectionPresheafArrow
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualSiteTensorSection EPI.ActualNativePullbackSections
open BiranII.NativeProjectionSectionLinear
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u
private abbrev PMod (Y : Scheme.{u}) := PresheafOfModulesOfCommRing.{u} Y.sheaf.obj

abbrev nativeProjectionRaw {X Y : Scheme.{u}} (p : X ⟶ Y) (T : Y.Modules) (M : X.Modules) :=
  MonoidalCategory.tensorObj (C := PMod Y) T.val ((pushforward p).obj M).val

theorem actual_native_projection_sectionLinear_restrict_tmul
    {X Y : Scheme.{u}} (p : X ⟶ Y) (T : Y.Modules) (M : X.Modules)
    {U V : Y.Opens} (f : V ⟶ U) (s : Γ(T,U)) (m : Γ((pushforward p).obj M,U)) :
    nativeProjectionSectionLinear p T M V
        (T.presheaf.map f.op s ⊗ₜ[Γ(Y,V)] ((pushforward p).obj M).presheaf.map f.op m) =
      (projectionTarget p T M).presheaf.map f.op
        (nativeProjectionSectionLinear p T M U (s ⊗ₜ[Γ(Y,U)] m)) := by
  let P := (pullback p).obj T
  let N := (pushforward p).obj M
  let g : (p ⁻¹ᵁ V) ⟶ p ⁻¹ᵁ U := (Opens.map p.base).map f
  let m₀ : Γ(M,p ⁻¹ᵁ U) := m
  let m₁ : Γ(M,p ⁻¹ᵁ V) := N.presheaf.map f.op m
  have hL := actual_native_projection_sectionLinear_pure p T M V
    (T.presheaf.map f.op s) (N.presheaf.map f.op m)
  have hR := congrArg ((projectionTarget p T M).presheaf.map f.op).hom
    (actual_native_projection_sectionLinear_pure p T M U s m)
  refine hL.trans ?_
  refine Eq.trans ?_ hR.symm
  change pureSection P M (p ⁻¹ᵁ V)
      (actualNativePullSection p T V (T.presheaf.map f.op s)) m₁ =
    (siteTensor P M).presheaf.map g.op
      (pureSection P M (p ⁻¹ᵁ U) (actualNativePullSection p T U s) m₀)
  have ht := actualNativePullSection_restrict p T f s
  have hm : m₁ = M.presheaf.map g.op m₀ := rfl
  exact (congrArg₂ (pureSection P M (p ⁻¹ᵁ V)) ht hm).trans
    (pureSection_restrict P M g (actualNativePullSection p T U s) m₀).symm

private def rawApp {X Y : Scheme.{u}} (p : X ⟶ Y) (T : Y.Modules) (M : X.Modules)
    (U : Y.Opensᵒᵖ) :
    (nativeProjectionRaw p T M).obj U ⟶ (projectionTarget p T M).val.obj U := by
  change ModuleCat.of Γ(Y,U.unop)
      (Γ(T,U.unop) ⊗[Γ(Y,U.unop)] Γ((pushforward p).obj M,U.unop)) ⟶
    ModuleCat.of Γ(Y,U.unop) Γ(projectionTarget p T M,U.unop)
  exact ModuleCat.ofHom (nativeProjectionSectionLinear p T M U.unop)

def nativeProjectionRawArrow {X Y : Scheme.{u}} (p : X ⟶ Y) (T : Y.Modules)
    (M : X.Modules) : nativeProjectionRaw p T M ⟶ (projectionTarget p T M).val where
  app := rawApp p T M
  naturality {U V} f := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro s m
    change nativeProjectionSectionLinear p T M V.unop
        (T.presheaf.map f s ⊗ₜ[Γ(Y,V.unop)] ((pushforward p).obj M).presheaf.map f m) =
      (projectionTarget p T M).presheaf.map f
        (nativeProjectionSectionLinear p T M U.unop (s ⊗ₜ[Γ(Y,U.unop)] m))
    exact actual_native_projection_sectionLinear_restrict_tmul p T M f.unop s m

theorem actual_native_projection_raw_arrow_pure
    {X Y : Scheme.{u}} (p : X ⟶ Y) (T : Y.Modules) (M : X.Modules)
    (U : Y.Opens) (s : Γ(T,U)) (m : Γ((pushforward p).obj M,U)) :
    (nativeProjectionRawArrow p T M).app (op U) (s ⊗ₜ[Γ(Y,U)] m) =
      (show Γ(projectionTarget p T M,U) from
        pureSection ((pullback p).obj T) M (p ⁻¹ᵁ U)
          (actualNativePullSection p T U s) (show Γ(M,p ⁻¹ᵁ U) from m)) :=
  actual_native_projection_sectionLinear_pure p T M U s m

end
end BiranII.NativeProjectionPresheafArrow
