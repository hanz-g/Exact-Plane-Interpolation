import EPIActualNativeFrameCoefficient
import EPIActualSiteTensorPureSection
import EPIActualNativeDirectSubopenFrameTransition

/-! On one literal common open the actual two factor scalars multiply
in the native tensor frame. The only local-frame premise is the exact
ambient readback of each given frame as a pure section. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenModuleFrame EPI.ActualNativeFrameCoefficient
open EPI.ActualNativeLaurentChartReadback
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPI.ActualSiteTensorSection
universe u
variable {X : Scheme.{u}} (M N : X.Modules)
private abbrev O (Y : Scheme.{u}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

private theorem actual_open_pure_frame_restrict (D : X.Modules)
    {U V : X.Opens} (h : U ≤ V) (e : O V.toScheme ≅ D.restrict V.ι) :
    (nativeDirectSubopenFrame h D e).hom =
      frameHom D U (D.presheaf.map (homOfLE h).op (ambientCompatibleFrameSection D V e)) :=
  (ambientCompatibleFrameSection_hom D U (nativeDirectSubopenFrame h D e)).symm.trans
    (congrArg (frameHom D U) (native_direct_subopen_frame_ambient_section D h e))

theorem actual_native_tensor_frame_transition_of_pure_factor_values
    {U V₀ V₁ : X.Opens} (h₀ : U ≤ V₀) (h₁ : U ≤ V₁)
    (e₀ : O V₀.toScheme ≅ (siteTensor M N).restrict V₀.ι)
    (e₁ : O V₁.toScheme ≅ (siteTensor M N).restrict V₁.ι)
    (s₀ : Γ(M,V₀)) (s₁ : Γ(M,V₁)) (t₀ : Γ(N,V₀)) (t₁ : Γ(N,V₁))
    (ha : ambientCompatibleFrameSection (siteTensor M N) V₀ e₀ = pureSection M N V₀ s₀ t₀)
    (hb : ambientCompatibleFrameSection (siteTensor M N) V₁ e₁ = pureSection M N V₁ s₁ t₁)
    (a b : Γ(X,U))
    (hs : M.presheaf.map (homOfLE h₁).op s₁ = a • M.presheaf.map (homOfLE h₀).op s₀)
    (ht : N.presheaf.map (homOfLE h₁).op t₁ = b • N.presheaf.map (homOfLE h₀).op t₀) :
    (nativeDirectSubopenFrame h₁ (siteTensor M N) e₁).hom =
      (O U.toScheme).globalSectionsSmul (U.topIso.inv (a*b)) ≫
        (nativeDirectSubopenFrame h₀ (siteTensor M N) e₀).hom := by
  let D := siteTensor M N
  let f₀ : U ⟶ V₀ := homOfLE h₀
  let f₁ : U ⟶ V₁ := homOfLE h₁
  let v₀ := D.presheaf.map f₀.op (ambientCompatibleFrameSection D V₀ e₀)
  let v₁ := D.presheaf.map f₁.op (ambientCompatibleFrameSection D V₁ e₁)
  have hA : v₀ = pureSection M N U (M.presheaf.map f₀.op s₀) (N.presheaf.map f₀.op t₀) :=
    (congrArg (D.presheaf.map f₀.op).hom ha).trans (pureSection_restrict M N f₀ s₀ t₀)
  have hB : v₁ = pureSection M N U (M.presheaf.map f₁.op s₁) (N.presheaf.map f₁.op t₁) :=
    (congrArg (D.presheaf.map f₁.op).hom hb).trans (pureSection_restrict M N f₁ s₁ t₁)
  have hv : v₁ = (a*b) • v₀ :=
    hB.trans ((congrArg₂ (pureSection M N U) hs ht).trans
      ((pureSection_smul_smul M N U a b _ _).trans (congrArg ((a*b) • ·) hA.symm)))
  exact (actual_open_pure_frame_restrict D h₁ e₁).trans
    ((congrArg (frameHom D U) hv).trans ((frameHom_scalar_coefficient D U v₀ (a*b)).trans
      (congrArg (fun f => (O U.toScheme).globalSectionsSmul (U.topIso.inv (a*b)) ≫ f)
        (actual_open_pure_frame_restrict D h₀ e₀).symm)))

end EPI.ActualSiteTensorSection
