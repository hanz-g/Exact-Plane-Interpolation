import EPIActualNativeSiteTensorIdealMultiplication
import EPIActualNativeFrameTransport
import EPIActualOpenModuleCompatibleBasis

/-! The exact named native site tensor with a cofinally framed
module equals the same actual ideal-times-module product. Its map
is the checked sheafification comparison, not an abstract line. -/
noncomputable section
namespace EPI.ActualSiteTensorSection
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.SchemeActualIdealTimesModule EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

private theorem cofinal_frame_to_subordinate_scalar_basis {X : Scheme.{u}} (M : X.Modules)
    (hM : HasNativeCofinalFrames M) :
    ∀ U : X.Opens, ∀ x : X, x ∈ U →
      ∃ (V : X.Opens), V ≤ U ∧ x ∈ V ∧
        ∃ s : Γ(M,V), Function.Bijective (fun r : Γ(X,V) => r • s) := by
  intro U x hx
  obtain ⟨V,hVU,hxV,⟨e⟩⟩ := hM U x hx
  let s := ambientCompatibleFrameSection M V e
  have h := ambientCompatibleFrameSection_bijective M V e V le_rfl
  let j : V ⟶ V := homOfLE le_rfl
  have hj : j = 𝟙 V := Subsingleton.elim _ _
  change Function.Bijective (fun r : Γ(X,V) => r • M.presheaf.map j.op s) at h
  rw [hj,op_id,M.presheaf.map_id] at h
  exact ⟨V,hVU,hxV,s,h⟩

def actualNativeIdealTimesModuleNamedTensorIso {X : Scheme.{u}} (I : X.IdealSheafData)
    (M : X.Modules) (hM : HasNativeCofinalFrames M) :
    siteTensor I.sheaf M ≅ (idealTimesModule I M).toSheafOfModules := by
  let hE : IsIso (tensorSheafificationComparison I M) :=
    isIso_tensorSheafificationComparison I M (cofinal_frame_to_subordinate_scalar_basis M hM)
  let E := @asIso _ _ _ _ (tensorSheafificationComparison I M) hE
  exact TauCeti.SheafOfModules.tensorProductIso X.sheaf I.sheaf M ≪≫ E

end EPI.ActualSiteTensorSection
